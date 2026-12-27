import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc9d8c240)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45588b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xfedf63ea)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1be2844f88f) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xe3dc024e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x114621440)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd7da8248)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c416)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf0dda256)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb9d6c236)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x122e3e272)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd1d9c244)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x131832)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x11ae2e26e)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e634c59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12681c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c456891) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1348b8)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5d03a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf8dea25a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x128e4a276)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xcdd94242)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xba16c0e81b)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1025fd260)) (leaf 0x3a43c86d0d61a834c61052)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe6dc6250)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2e45a835) (leaf 0x2bf))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11762726c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xdbdb024a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152874))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x10ce12422)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023e470881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf4de2258)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11d88a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x125e44486)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 23 4 (by decide))⟩,(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(prev h 33 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22844c889) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2342)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x106e0640a)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xed5d33a4)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x11ee36270)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe0dba24c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfbdf03de)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0xc658523e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x13c8c8)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 24 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 17 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcbd9031e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45582b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1005f93f0)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1288a0)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62dc59833) (leaf 0x2b7))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x115623444)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd9dac248)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e41a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12c828)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x124e42274)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3345686d)) (.fork (leaf 0x1422644a889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x123816)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12a824)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x11a804)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x138840)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdfdb824c)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c456831) (leaf 0x15587a))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a268)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfadee25c)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x16625449883) (leaf 0x129e4c496)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(prev h 34 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x122814)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2b45588d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff260)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe7dc838e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728e3)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x15224444809) (leaf 0x118e2a26c)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xdcdb224a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc48831) (leaf 0x153876))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x10de14426)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d8aa)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x126e4648a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd5da4346)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xba16c2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x108e0a264)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xeedd63aa)) (leaf 0x1be33c658c7))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xb7d68236)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1398c2)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4d897) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe24e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x11361f26a)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x14620c11803)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12f82e)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x12d653278)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcad8e240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xff5f73ec)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144858))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe45c124e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x114e22442)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x141852))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd8daa248)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x151872))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d418)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf1ddc256)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xbbd702de)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13a844)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3946686d)) (.fork (leaf 0x1722644b889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd259d338)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeadce252)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x13623445883) (leaf 0x11be3026e)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744a88d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b724c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c456891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x110619268)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12e82c)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xc357f2fc)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x12964b494)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 34 5 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xced96242)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1422741081d)) (.fork (leaf 0x1622b4558a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x102dfe260)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c738c)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x10ea1b) (leaf 0x117e2826c)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d81b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdc5b124a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x10d613424)) (leaf 0x1101d9)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xbfd782ee)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x14224447889) (leaf 0x126645488)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(conC h 6 (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1de39c678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd55a3344)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10760740c)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e4748b9)) (.fork (leaf 0x15629c51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xeddd43a6)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11fe38270)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12781e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x102a03) (leaf 0x13583a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11620c05803)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfc5f13e0)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc758723e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x12c651278)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 17 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728c9)) (.fork (leaf 0x10e195) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x121892)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1308b0)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689510))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe65c5250)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1368bc)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b627c4d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12589a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x10c611266)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbdd742e6)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x125643484)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd45a1246)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x106605408)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844e899) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xecdd2254)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x11de34270)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe05b924c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x11161b268)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfb5ef3dc)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x12a64d498)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(prev h 34 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x103e00260)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1378be)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f63cc59873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x10e615428)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5602c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf7de825a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e80c)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x124818)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12b8a6)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f897) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe35bf24e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762dc598a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12222408809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfe5f525e)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x120810)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x13d84a)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xca58d240)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45582b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xff5f725e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe3dc037e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762dc59833) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1b62744d893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd85a9248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xda1ac32863)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d264)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf15db256)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x12363f272)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da394668ad)) (.fork (leaf 0x1422644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd1d9c336)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x1318b2)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xea5cd252)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb255d2b8)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x11b62f26e)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdedb624c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822c456831) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x10fe18268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x6a054)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf95eb25a)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc357f23c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x12964b276)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xce595242)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x10d1ab) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x10216d) (leaf 0x1025fd3f8)) (leaf 0x10f1d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe75c7250)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1722d452895) (leaf 0x63e))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11762744c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xdbdb035e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc56831) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10d613266)) (leaf 0x3b03e0700d91ac3504c058)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023e460881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf55e3258)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x126645274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(finish h)⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x107607262)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14e29451883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xeddd4254)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe0dba372)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c436)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfc5f125c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0xc6d8623e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 21 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x121812)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x130830)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe5dc4250)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13683c)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12581a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x133836)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12c8a8)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xbd5732e4)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x125643274)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1722644a889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123896)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x108a0f) (leaf 0x106605262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12a8a4)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb4561234)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1388c0)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdfdb836e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ee1dc39857) (leaf 0x110e1a432)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef25c)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x12a64d276)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 123] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x122894)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xde19c17827)) (.fork (leaf 0x1da2f4568ab) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1035ff3fc)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x129822)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13783e)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f63cc69873)) (.fork (leaf 0x1422744d895) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10e615266)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf75e725a)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc157b2f4)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13b846)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd65a5348)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10960b264)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b826)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)) (leaf 0x1e639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe2dbe37a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021f42e83d) (leaf 0x113e2026a)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x18620c21803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12f8ae)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xc8589310)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x12de54278)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 62 [64, 46, 30] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcb58f240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba1540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xffdf83ee)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x128820)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b5))) (.fork (.fork (leaf 0x102181) (leaf 0x11562326a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62744d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd95ab248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xde1ac33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf25dd256)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x13a8c4)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(bitC h 63 0 0 (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105e04262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f891) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb355f2bc)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x11c63126e)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b736c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x110619430)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x79072)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12e8ac)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc3d802fe)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x129e4c276)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcf597242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xea1941a825)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x102dfe3fa)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728e3)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x13224444809) (leaf 0x11862926c)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xdc5b1360)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x10de14266)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x85)) (.fork (leaf 0x16e2bc548a7) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xc05792f0)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x16224447889) (leaf 0x126e46274)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc5382f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1328b4)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1662ac51883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xee5d53a8)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x11b806)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x139842)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021f43685d) (leaf 0x1358ba)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12620c09803)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x12ce52278)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcd593242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x101dfc260)) (leaf 0x1e634c49853)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5388)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bd))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdb5af24a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x10ce12266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b452825) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x11d80a)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x125e44274)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722844c889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd4da2246)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xea1942a845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021c436851) (leaf 0x106e06262)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844e891) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xed5d3254)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11e635270)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe05b9370)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11161b434)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f88e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x13c848)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd159b244)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b45288d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x103e003fe)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb155b2b4)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x19226444809) (leaf 0x11a62d26e)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2744d895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b454831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x134838)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf85e925a)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e88c)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x16228448889) (leaf 0x128649276)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x124898)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf05d9256)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x12263d272)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x11462126a)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfedf625e)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x120890)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13d8ca)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x137c3dc84ba9ebf237c2a389730a813d76447888306813d6e1b4833a9eb31bbc3798eac9eaf0cec10a82131d553d5647187211d021c927a9c20303fe3aaa7a8c209040e3aaa7a7cd831b253be677c8bc29e9b3be45e04f4b9df22efa7a4cef917793d1e77c8bba9dcf3b9c56a4f459dce2b4a7a1cee715a13d067738ace9e7f3b9c5664edb9db62b1a79ecedb15893cee76d8ac29e733b6c5604f379db62afa76fcedf154d3cd676f8aa49e673b7c5514f319dbe2a82797cedf153d3cb67778a969e573b745234f299dba2912793cedd14853c9676e8a409e473bac51c4f219dd2288a78fcee914413b8e7718a109e3b3b8c5074ee59dca280a76ccee5140138364f98e0d1db2279278dce0d13c13c6646b840a9e2f23640e84f1591b2029a789c8d900d13c4646a805e9e1f236401f4f0d9136199c3fd4f0b91be151c4ae85449e13114c46185f09e0f083c7554f0589b21512781c54b098e14b2780c4a7095223ca77fc64f101a1f6277ec64f101a19fa77dcbdb0cd22f7277ccbb71d722ee277bc0d311bd3bd646c84e5014d3bce029804c9c1f237429689530a553b5650c8a1b1d9f102402e88e29da328a420f8a2a9dbf2a6c75b8a9c9db72aec2728abc9daf2b9457b4ed395ae2b64770c0c111ba140c46f4ee795923afc5654ef195122a1c48a8a609ddf3bbc53a8a849ddf3bbc7788edd14923bac51d8ee7144e3b8c50b8ee11da63b5c76d8edf1da23b3c6c88d8f134d3b3e76789b49da33b444e14edf9dbe273276dcedb13b53b5e76b89ea9da73b4c4fd4ee19dc22822778cedd1dd63ba47718ee514ba297c5268a47146e28e45158a231422280c7788ed91daa278c4f289df13a6383c4e84ef193e612144f74eef9dba3bac7748a7114e629847768a59148e28e45108a191212286a776ca611496244c5264e0d9c1a273c75989d09c1b3b544e94edd947a3af451f4eeb9dd23b9c5124ee99dd23bac76e8ed91daa27d44fb89ef13c627944ef89d31c1a2742775cee514093ba67718a129dcf3b9c7728ee1140d3b9e7718a149dcb27f475d89fe9dc7282c75a8a0c9dc33b4c76e89f89da73b5c76989e89daf3b6c76b89d89db73b7c76d89ca9dbf3b7c7708d8f1b1a2692770cecf13653b7e76889c09dbb3b4c76c89e69da73b5c76989d69daf3b6c76b89c89db73b6c76e8d8d1b16268a76ececf13613b6e76889be9db33b4c76a89d49da73b5c76989c69daf3b5c76c8d8b1b12268276ccecf135d3b5e76889bc9dab3b4c4e28ed51dae361c6c2899c9daf3b3c4d54ed59da226e2769ced31daa36246c3899e9dab3b3c4d64ed393763b4646c89b69d9f23544d44ecd801225440054ecb8012253c0054ec9801225340054ec78012252c0054ec5801225040054ec3801224b40054ec1800a240c0034ebf800a24040034ebd800a23fc0034ebb800a23f40034eb9800223ec0014eb7800223e40014eb5800223dc0014eb3800223d40014eb191b6235c4774eaf91b223544764ead91ae236c4754eab91aa23644744ea98016234c0044ea7801623440044ea58016233c0044ea39196002a750c8c700153a7e45a800a9d3b22cc0054e9b9162002a74cc8af00153a5e456800a9d2b20fc0054e93907a002a748c7a500153a3e3d1800a9d1b1e840054e8b8f3e002a744c67d000d3a1e33d80069d0b19e40034e838cee001a740c675000d39fe33980069cfb19c40034e7b8cde001a73cc66d000d39de33580069ceb18f40014e738c76000a738c639000539be31b80029cdb18d40014e6b8c66000a734c62f0015399e316800a9ccb13e40034e6389ee001a730c4f5000d397e27980069cbb13c40034e5b89de001a72cc4ed000d395e27580069cab13a40034e5389ce001a728c4b90005393e25b80029c9b12d40014e4b8966000a724c433000d391e21880069c8b10bc0034e43885a001a720c42b000d38fe21480069c7b109c0034e3b884a001a71cc423000d38de21080069c6b0fc40014e3387de000a718c3ed000538be1f580029c5b0fa40014e2b87ce000a714c3e3000d389e1f080069c4b0f7c0034e2387ba001a710c3db000d387e1ec80069c3b0f5c0034e1b87aa001a70cc3d3000d385e1d680029c2b0eac0014e138752000a708c3a70005383e1d280029c1b0e8c0014e0b800e0e840024e09800e0e7c0024e07800e0e740024e05800e0e6c0024e03800e0e640024e01800e0e5c0024dff80060e4c0004dfd80060e440004dfb80060e3c0004df980060e340004df780060e2c0004df580060e240004df3870a00226f8c381001137be1bf80089bdb0dec0044deb86f200226f4c3770011379e1b880089bcb0cc40044de3865e00226f0c32d0011377e15c80089bbb075c0024ddb83aa00126ecc1bb0001375e0dc80009bab06dc0004dd3836600226e8c1b10011373e0d780089b9b02d40024dcb816600126e4c0b10009371e05780049b8b02b40024dc3811e00026e0c08d000136fe03980049b7b01c40024dbb80de00126dcc049000936de02380049b6b01140024db3808600126d8c02f000136be01680009b5b00ac0004dab805200026d4c0270001369e0028025000d36960028023000d368e0028021000d3686002801f000d367e002801d000d367600080150005366e00080130005366600080110005365e000800f00053656000800d0005) (ReplayFast.packedGroup 6 0x40ce3fe899b10013ef67218fbca063398472e8524a05f118423484909f7b3ef47584ff39fe62372812d025083e237401980351b5a36bc6d5901d11ce092c80f902111c23f243068183030a03ec09c862b1e4540b63ce83cf1ff940ae21b83f2a0530a7447150279cc6397c29250259b5e092c20f88dd006600d46d68dab203e23848108fc90c1a3f6c0c181850272239c46e88231b5636bc019803511ba407c47088df1b5a40847e4860d030a06a40c180fb1be6408c01980351d763acc44e85ad0b4e395c2708ead086e11cc24c864f1d613a767e4860b0c063acc6ca843d1f4e11cc24f8e9ca047191c6f950218f061ddc147501f9f723fb43c1828ea03b3efc7f68fdb1f91406e1a680f3067d3ef67de8e850d394066224868308de1a8471f8f6ea02f15cc25d5015869a0cfa809cef500da0cac0545011a0122392807c231125e08ca7dece431f7940367588f6f0d021904351500b91ba152c25e852ea013237c1908f7aa00f343417d8d0ea00b20ec18150038daa257436950018d561aec3504ff581e60d126f9c69f131a1a727f8c74b11e53c466b08ec91ac53fbe27187fa9d3b1a0c3c98fff1d393fce7298e550a493fe61e78ff89f8b16342c58eac9da33dc44314ed791221f947ea88f3103e15744204f23913a138c2d34fe18e123f827fdc5e9130217ba790c41f00663b3c46e80351b5a36ac7598d950f3a3c843bb8fb90d0610f47e488e108e6180c306860b1fb6127c0c1818511ce03b407d86271f4e3ffc74e4f218f3a107c46e8033006a36b46d78dab1e420f3c7fc8ffb0c563ff2790c8e51b6e2c2c6d68ad71b6a2a1c7968edf1b56292c6d489ed1c1a3b947718f211e463cac52c803314c229b476a8a1f146a3ca452a8a6915062a4c79a8ab91db63b9c571803513be3c6c4f88ed91e3a28745188f2714a2299453f8a911e662adc76b8ae51e7a3d145708af316122c7453a8a79151a3cc455a8f3b1e862b7c5778b0716322cd47688a2d1e4a293c5318a7715163cbc5588f391e822b745758b05162a2cc45a48afb15fe2c445968b4516ba36546d78d9f11ba3f146f888df083e3b3c7f98c0b1b7230c46d18bef17fa3fbc4708b77033a06840d48ba916963c4c5ce8b5700d62dcc00b8b8700c20e1c788890b1fe235446588fc90c0a18343058fdb166e2e2c0c18d7511ce351459f8b99022e03ec0888b53174e2aa45918b5f16de2ed45568b2716d22e0c77c8f3716762dfc5cb8f3f169e2e545d28adb16ca2e8c5d98ae916f62ec47a68afd17223d2c5ec8b0f17422f545928baf17da2ce47a48bfb169a2f446048b6317d230645bc8bf9171e301c5cf8c15175a30bc7a38c41179a2f945fb8c05182630ac61e8c591af6237c64d879d197e35a420f8bfd1df622745f08d5b0b4e2fd42728c0301ae303c18d81ed06460c5c6138cfd183a34cc69d8c3b184208fc12b82a9127a315461b8c8518e2332c622828f18de3144625829d045208946408c6b18ce37cc62e8bc5192e31f463c8ec918c22f246558c93191e358c63a8bdf1976329c6518c8b17e6332465c8cb7193e300466b8cc71fe93a76473889d1eee3dc42d688f31d3a3dca7ffc6dd103e1a827fec48b12ce12327fdc8e11d9e06143068fc90f06092c1474ff98c3610ec2454e979fba169c74b889911e53fde2c385851d593fd66628cb5181a33546698cc3183e33ac6738cd1186a33ec6718c491a1233dc62f8d0518e6346c6448c9d196633046678cdf19e6340468b8d251a5e34e46a18d4d1aae357c6b38d6f1af236047a78d7f1aee35b46b28d5d1aaa35246a08d371a5a34746904ff39a4e20a46944ff18f06092c1474fef9fda1e0c125828e9f8b3b3c7e28fb91fd63fb62fe843b08d93fae3c18fe9927a0a3a7f3c44308d93f9671a8eac9fc723840828fa89f7f1ddc7df4f999c96149a7e6cfc71f9a17f47cc4fe18e0e3ab27efc0db11bd3ede3508fb71f853f762d8897f0b513f6e470860d01f2060a7ecce451cba3ac27ebc53d12ee14fa7eac6db0dba23ca7e8c6810c8a3f4434f4fd3913a20d42d385870b0a3dc475686630ff53f46414863f1f9f1ed41824fcd91c206147e5c60d1f9311b44b3846a9f8f1e0c3bb82909f8b23847d4811503093e0e470860d1f053f0e46e852712ee14927e0ce471ede3ac4740869c9f5b239c0798fac9f7f1df43c188e304020a3a7dece811d613eee366898d0d953ee62fe8f949f6f39747b74fb591ba14943508e611edd3ece329887d0fa93ec60c288e09f5f25b47d74f559eaa238a7d7c4c31d5a1a04323869e9f5b0d2c1a04fab9ee23c327d4c18111c13e9e386858708860fca7d2c51b0a423c2a7d1c5811f4322742d34f9f8e163ab27cec58111cd3e6e76483729f333e54148843b0f0611b27cbc6810c8a1a7a7cac777089211b27c9ceb11ede196c3694f9191be029418d8ef69f1f1d1c7584f8d913e169a7c5ceb70af2130425d4f8989c23ab27c3c8e1032603e40c34f8591be137c29e4f8381da062a7c0c26f04d63aba7bfc4fd1ec13df641a88371ef7035446f4f79916e21ec41388c89eef3b3445e8831112e23327bac6cf13121b4a7b9c8e710d626544334f718f6e1ee47564f6f8dbe1b647584f6d87761b7c3514f6b857e0d127b4c2cf1ecf0d9c19d4f638e7e3d8a7b2c21704323aaa7aacf550e4a3d8e3a08eb09ec3)) (q (ReplayFast.packedGroup 6 0x237c09c8149028e035c18d8e9d1cba0b6c83250698b5216c40fc836b0b0638bc72e503791ce237c7ef8f7b12360c8c7378ead1c5a0d3410085b111ce03cc0a5833ea09341247ed903720c241bc834849908061244471843d20f541a67e388dd104641bc7fe90471fa23fcc46e88231f8e3f44813903920d223744118df3087a1a0c2378fd90b6238b47278ead1cde0c6c1678302a0df1e4c81fc20d051941a6106828c9fa337cc7588f6f0c9a1a84471868320f540de6d58dad202538be167833aa0cb24ec1a04fb5858a0cf27ecc6a10db23f647da4e6f8cc639bc400507b84020a327e7c8dd0bfa37cc7cb864d08060ff47e7507fa03a237274ed0271fe62002838cff320f141de7598ebb1b5636a46d78dad006600d46db904111be237483b90611f9a237c83090132012239283bc8e520ee36ac6d7803320823f1c75d8da91b5a00d46db841f11ba1e2c3c9879b051a07d410888e320e2412474e83fd20fd3a766d58da91b5a36dc75d8daf006600d482090770f161e6c3c9828d042207d447190712092107c74e500991be41847bd8317063e40247ef891b1efa13947e388dd0bfa413c71f848308fe3eec331865d1d6241ec7e3904f090610ec28285d320ca3ab44718e2f03ea40dc146507ba0f640e283fceb31b3241fc7e88ff6a0e33f1c20f88dd0bfa10ec7f6904f20d60ff424e907111be23747598d9920d206847fd85051fa23ab2834c8df11ba3f7c7bd8f9109ca0c5c1918f7120d2207c413903ea0d323747cb90691f9f3ab47588505207141de83b88e4a093238446f81a11fbe04f47d4507780663acc75d8dab1b5236bc6d680351b6e410446f841f1ffa3f1c83b90491f8e237c46e81a10356051c47080d70bfa10ec7f6904f06360c8418b83231ff638fc24e849f1dae14147e7906f103e209c414905911e60c143da904d103220143318fc51d5a41d41fe906ca09341247e388dd20e23fb2824ce9d209641ac82484e501ae0c8419184db09c241ca824c8dd006a3aec7ee8823209141de20f8ffd1f8e237c46e8fcd1fbe3dec82584e512360c7c18b832320ee04f47d4904f1c7e41ec83c50739f8e41cc835ce3f080611bc471843d20d53a764708fc711ba36547e4901d0c1a060c07d8e9d051a07d410888e3205641fe7598d99113a169c2708ead1fa3198c7e8507d83ea238a837cdf31fe640047b78eb120de1b527e7c8dd1fda413c71f85fd20f2207c41388291f9e40f283dc81f104e20a47e7903da09e127c24e8ed7207941e66f99001206a40cc8138eb0a0cb413c24e8ed707fa41947cb8eaca0ef3e8c44e8fa90b12169a83ac8e10892230c2f550719f8e23742fe882320e141ce7b78eb10cba1b543418681051a3ab40fa83fd11c541c66f98581113a3e8c2d68ff31c823dbc75886a120df1934341906d91c641ae0fa828ca0d33bd482988009e233c446b350679e223592832c827103e1df41fe904f1ee2127c81ed03d2099403e80788e2a0c7202c40488f2a0c3187c0d488e0a0bf10f42374f8b89fa137c7c5505d903223ca82dc8bd1199416644b889111e54106820841f1e25415e1a48342a0ab0d0c492833aa087410c24850539d063a1c34e501391c206144918fa8a09f17f421d846e9deb39dc73c869c9e271884816504392b2124a820c2b32082239281dc65311c5409646f82f305de035a790c40311c60d3432a822ea083092c129904111ce3c84167833b124a0d0a790cebb1e4208fc125904111ce00d46d48daf11be36ac8108dad11ba208c6f9864f204a094c81d8eb1083e36dc6d08d9f1b2e36548218e5d11c23f6c0d081a91fe6409c7898ffd00da400400c80a91dea035c191904f1001410e75d8f21047e092c82088e7006a36a46d78dab204236b446e88231be6193c812825320763ac420f8db71b42367c6cb8d951fbe3df48219012a0a316dc2d84e5d91ba17f430f8ff3204e3ff4800904f1002411e35f86b30d41404e7f19012a087139420f88dd0bfa409c82788012002185c7fe504f91ce0b6c19d8925068540ee473840311c60d3481d504191ba208c8208da91b5e237c6d5803304964084812841f11ba36dc01a8dad1d76367c6ca904f0496408446f841f11ba3aec2fe843b0c3e11bc7fe8e3f20860c6c06b84e5028e41247ee50438496408480088dd0bfa237c7e08ff3204e3e8c81981472085413e47081a103523c4c7fe806d20020064054904f0636035c2728fdd1c82411c72e8e6120961492827c8df1b6e00d46d68da91b423acc6cb8ef5113a035c191902309b63f7473287fca09b17f421d8ed708de38fc24e849f1d6223cc32e8891102e2012825c45f08ce1242811cebb1b463ef481183f51ede3bf47585023913a3dc43fd84e120463ab2824d031208f37cc3278eb0a08b0af418150438646035a7e0d021200238fc75d8da31ede3ac47e08efca08336a46d788df049636dc6d680331b5600d4812841f1b42367c6cb8d951fbe3dec18d83232082408446e85fd087611bc71f882311ba17f42729021083e3aec6f990351d62409c81990010c2e3ff2820cfa9027a404e8098f12a07f40fc81e8eb09daf22fc44b861d119940f681e88f31dae2064401503da0661fec40c903ca07f197481987fb102e40f644b88f2a0771954117503991ba14a472d8526a06f1a0c3b65027a04e237281ac65d1d06) (ReplayFast.packedGroup 6 0x239c0fc85b10b52160c1b59014a13f23842d485ab20c2043c7d45069859e0c6c8264f2191ba239c7ed8823203a424676788e71f7e37cc820893d051e424424c84031e42413c471823d043e41a447050919be6193c758506981f20cfa820c683087a1a8423784991edd3f8e46e80351b5e36ac7598fe32082208c84688230c4224f48169021082e37cc3238eaca137188420b85871e45423646e854b09fa12f4295502391ba409c73285fd0c1a16bc4708589030541067f18ebb0c4240b42089040a03f060c4704fe39fc6208c46e4fe39fc636dc6d68dab1b5200cc01a907f11be36bc759901f204642348309012a11b238446e908d0c1a060c07d9024a11b24f48108df311c2237c46e8fc9204e3fcc8188fdd1c56107484a9097033a426484690271fe642546f9879d055224f446f88931132228484d80d7204e2374472830320521ed4178825f0992194c3ed852511c621dc2ae827120d142362d786471fed408e6d58dad203e237c81190612025408e7f18db71b5a36ac6d48033006a3acc80f88e10f3a36bc49e88dd204618340c180fb1b5e00d46d59021113a37cc759908d0932104424885a7086e13843238eaca11b00d46d58daf204237cc75d864f1d61408e75d9023127a40847e4908d2115408e44e8ebb127a40847e48df3204638dc7158eb11ee23bd482986412121408e3ce893d20423ff480090472045409684e88df213623948128302a13b227426d85a70b5e105c7329094a0d33f5483488f2a1370c6c4725099893a156c318509791be3f7c48d8f7aa12b22747b890938ffe262440150919f121ffa847c31711e1423671b8e4111be3f7427280d706362392845cdf30c9e3ac2844c31b11c940c681888dc9f3339347cc501f9fc600cc6d5803511ba36bc2fe85810c2e407c44e9086a03f237480f86170f3a10ec75d893d20164084758864f1be5407e49e901ea10f23747f990310b5d40d626184baa0b718a482d5029a052239281ec47b090a11ba7f5c6eb20d140a61818943060d4116472831920893e0e23d848508e9413618188e49be3226c7b887fea01738dc71f84909e2734ec7638d3c9fc736ac6d688dd1f823edc01a8daf1d663f8c46e8ebb079e1e7478988dd104623743ce83cf0c3610ec6f784ff20724102789cf1310522394183883b03da3eec32e8663201638dc6f8500b9d62402c7158df0a0173ab427e900a9e2723747e184c91e2641027f1c8dd1b5a36ac7f188e1209a18348428f82a09b36ac01980351b5e3f2449e90209f8317f43068f83210a23826f8d02d0c56404a789ce371e2541063ce83cf106a41026f7ce371c7e125a820ceb10cba0abc7dd5085924e060a7f1c8dd006600d46d78dab127a407a7dbc0331b6e00d46d68daf1b5236ac7598fb711ba3aec7f188df210a237446f904120321e7475d843b1bde24640d081ad033e035c7fd883703da141447283171be238dc7158f711d5a1a0433186cb0daa11ec7b7904f0d323a726f8c8dd08763fec472879d1be23b5c2828ebb092240bc245849d093e24f41548fc1103e209c41488f320b20c1476487bb11e2413440c88050cc63f14756907507fa40a41474fc1927a38fc75d90711f8137be46e88df208240643ce8fdf1ef63df42728def03da3fac8278e3f207a37cc83c90351f763ac433190390a0a3ab471588dd11be410480c879d1efa3f7c27290790c2e3ff2842c8e10342404a7f1c8e710463efc47388df1fc606844708fcf11c608041b490829fc7239c7f18fcf11c608041b490829f6f36ac6d6803311ba237c82080351b5e3f2449e90209d2f23840d08fe2a06f0b141a150839f9e238c80d88e6a0db32141388c86a0d3127c3d3503d903e209c41488e5060a0c5c3dd903c9fd71ddc7f5501991be029406b831b11c941062fe88e103423e0a7edc5fd1fb541de758864d0e5141fe83f8dad1b5600cc01a90772082237475d8daf1d66406483b8dab208236bc6d688dd1d663aec019803520fe208c83450199046107c7e388dd20322384809862320da238c7e5868321063f1c83688e31f961a0c35086db11ba3ffc80c90130c46238420f90370c061834305818301f63a5c26b8f6f1c8241cc2d65037883e4064809862311ba3f1c7e1903711c63f2c34186a11f6e3f7426b8f6f1c7e10f4237508391ce3f6c7db80f9069a239c27185a9115242060fc833ea0e7224c44c8fd4a0db37cc46e840307fa3e5c32690371d623ab42a584fd0a553ede7208fb6a06f37cc20190369cbb219c4c0886ca0d3237480c88e120d2183472e5069a032238420f88dd1f86404c1e79069034a3ff272ecf830272060a834cfc71be61e4c7e5906b11c640de1fe8f970c9a3ab425e8eb0a0333f1c46e85fd09fe3f3c81c88e320323f2e1488939051941fe83b8dab1b5e36b4019803511ba41047e68fc720fe3f2c31188e1083e40747e488e70c1a060c07d8f229fa7138c7e9507b98ae31b27e5c8e102723f2c0c1504999963b1466650679aba419a83fcdab1b5e00cc01a88dd20823f1c7f6507791ca36a46d7904111be41dc47388dd006636dc01a8dad1b563aec759907f083e412446e88e710463f1c2fe904f1f9e38fc471907b0d061a847ec8f6f0c2e237447388230bfa40e42828ff3204e1a0c35087931f9e238c20f8df3206e3ff480086b320d223742fe841f11ce))) (q (q (ReplayFast.packedGroup 6 0x296c5368a7515013ca67948a551e5a3bc45344f2b9e5a3bc47958a6d15063bbc54c4ee59da62b8a884cae515ed3b8e7698ae09e6b3cd4771910b150644247958a6e9dc72a548858a7514f9442e8848a6b14d23bb47938a50a2133c9c7948a569e4f3c9c884910b1dc63b948838e0ca2173b5450f5109a1e628ba883c9ed07a227ba882cba91d862eaa881cbef1d822fc2880cbfd0d0e2ffa87fccbd0f3a32fa87ecd29104a349a87dcd53217e354278fcd731d9635d287ccd7b1d9a35f2795cf2914b63cac8798eeb146d3ca679490f91daa3c7a87cd0f314653b4e46e8ad71da623842848ad8a1ef138c30a85aea1eb2d7c0b48b60a1e728a420f8a2aa1e31ad43568804a1df015402650ed877a1ddc6f950eb8eee0ef4344869ea1d3071c0ee81bca1cf0edc29750e589b2150a871c64d0d4d438635086a7077639dc75850df8b7216dc7b750db8dc6436a86ec4010b39436e3738eb0a1b31bfc1fe83f2a1af42f486ac43708723ab2869c411091a39142d650d191be15048658e291d61433e3ec89870fb538f671e8e470919433638f88e2a197237c6f78e550a8143264738863132221aa783c20b1e0d431e19f88e6a18b114c30d848aa18714a446e4ee19dc2142447050c191be394c72d853ea17f22041a788e6a17b123c80490bb89363ac285cc0ef01e23aaa85bc0f1009942d617b82f91d5d42ce03b807b1d5542c616c82d71d55422e47186530ee21be443e9010a013123c71c848aa0231c844714fdf86920b141a2509982aa3aba7e7c4af096223ca812c80f101620244068eb1095612b44794f199a1a20446874fa78e9e1d44758508d824a24140944def8a7a237a728c8e5061224cc182509f8f0a1e444794ff586d23fd2830c7b5209938b61fe846ca14715942b088f2a107158c2b488f29f3f1c347cf50af8d123ab278bd09b09c622747b887fa9e2b4164402507f91c217f483f50a19ede3ac432086a4a0e30c648384da191c2185c2c085ea9b6f17f42f34fc78e9a1d24758507f91c213fc21d861b1ff541061ac822c9b5313243ef506b9232035a7f1c5c711e536ae32e90331b5f204c40b88f29b5b237401980351d7636b46d78dab1fc641ac47388231fb640746d48fc311ce237426490409b5336bc6d6906b11ce237c83488df1b5636bc6d68033006a23746d4907f1fc641ac473901d1fb6208c7e38db71d76368c6d08eb31b32365c8208ff3204e428441b8f7d1312035c82688e512323c5416d80ab0ffe083400d88a9114e0a340e9825d0d063c5c35a86a0a143237447388231fb640748208ff31f8e37cc3239039206241bc46f90a111ba239c411901d1f8e42bc47182011d2e0da484150a1a142428c106828d087a11bc716906112c611fc7bd909f115209740f486691f7538b68188ff31c5a40e47278e51210e3a74454866904b93f4624c840308de238c21e8fca9c5b3ab47168e2b0b6141067e390411fa23f2c20188e2a0d736ac7f18daf00663f1c46e80351d763acc6ca906b0c42208c1e78df30c9e191c3298ff711c63f2c3c9843d1bde3ac484684c91d5a3f0c20b8fa708ce125a6f7c4991bde11ca84bcf6f0d413e9e21b841707e63e9c387828ca0b71e5482d502396222c9a825cb5f02b22d827e6c4fd1f0941ae835882311b9406624e849f20b141ae6db8dad1b5636a4019803520fe3acc6d78ebb1fc641ac80c88dd1f9a412c71589632046425c78c85fd0c1a23840c1858920493f3601a8dab1b5e00cc7f18fc71b6e36b46d4907f1d663aec835901911ba3f347e48fed0c4e183447081830b12409278ccecf1c0e237c7e390391e3240c47e388dd12fe3f3c0ce90991fbe3b2c80886531be540464718fcb087a1a0c45b88c910863f727e7cfc711c241d47e790109e33421c2c085850ae23fdc7cb8f19081a0e5428985109fbb1e4c3b650119f96238a811c4db113a408c84a504b91be23748258ff3206240447ee9061212d412e2fe860d11c20614313904aa023227426d9031204e16ac2c39094a0e3073c0f74fdf9be6224c44c8fd50d421a0c7e5903a9f43136c7d0501991ba3f0481c8fc71f92237c6f98647203238ac756850511c2068480950199f8e237c46e8fc11f9242bc4718fcb0f2640647ef8e0720e13f7e7fe81f520c23f7c8088f7d1f7619a4333825d027e3ea480488e4a15f3f3c47081a1202541c68239070a0d736ac7f18daf00663f1c46e80351d7636b483585fd0c1a23840c28627215e412c71b908aa15f36ac6d78ebb006600d47f18fc71be6422c24c8473087a3f2c32988e29e4310442d6509189c24252825c46708be412c7dbc95b092941ae7e38fc91be641047e5906b11c619347584fe391ba00cc01a8ebb1b5a36bc6d58fe311ce208c7ed8fb71f86132446e88e710463f6c848901c9f6f36ac6d680331fc636bc01a8ebb1d663edc79088dd11ce237c80e906911ba239c4118fbf1fb640e48188ff3214242bc8309012a15f237447388231fb63fcc8138fbf1be6191c81888e1207242bc20b8ead1c9e421c1b5865311ce238c0fc80f9202942be3ce8df30b62393c7168ead1cde411c7fe50ad91c213fc2f750ab91ca0b3c18c904ca1531ca447150a7907240a2852c667106a3eea82bc2bf20ad41a683488e4a1471074453909ea14323744118df30c2e14147e788e32142105c3238eaca143) (ReplayFast.packedGroup 6 0x3cce7998f26a1e73ccc53c90f321fa2a3a79fcf331e7e3c7c53d4f139e2643ea8f4cf1323d143fe87f91e8a42f342c68d52159a12346a909cd0b1a3148466848d18a41f33a467d520d99d233e2905ccab1db148266418c98a40f320464c52059906325a901cc81192d480662b8c6ea3ff30b462051fd985e31028fdcc2d188547e66178c42a3ef3cc460c4ef9970e3be28facb891df147ce5ae8b70a3e32d6c5b851ef96ba2dca79acb33168d44268848b1e9e4f29e479f4f339e663c9c5294f33949e299a7a7cd6b1e9d3cf66b48f4e9e8b35ac6b74ee39ad235ba8f6d1ed160d44268f6910916113d067a08aeea3db47b47718f451e7a3ccc79a8ab6a3db3d0457a51eb9e822bc27a7cd6d1e9d3c466af8f10a1f7353c87d51e99a9a43ea893cd4b224d479e6a491269e27349478950ff9a463c4a883cd21220d3c6e68f8f1a9db332ec76c4f1d99723c72824ccb7209243fc6625049a092334a8f2cc8923c731cc8f0cc5f23bf31248eecc352237307c77dd10118193cc65eb8f309e732f4c79c4f3b979e3cea881cbcb1e8544067a3910122062f2477d8bdea207440c5f95101a202300277ccb991df13d365cb8f4c9e972e547a5510597223d227a3d1db1e8e44145c7911b173d44168828baca3b72de48eccb6323af2d348eacb3923a72c948e8cb0f1e5f2bf479bced315d13cfe54690f29da743f47698f3f1e6e2ab45458f2e9da73b4c56d50fd94ee3c7e5278a629e4b277c79250f993ba3c927a7cf4f21f23c7c6bc50f9a1f236027a7cf4f21fa3c7c6bb50fda1f235fa789cf131a7243f46974f139e26350a883d1071a6e43f469651079e26350278dcf1b1a6a43f46954f1b9e2634fa76cced921fe332276cd04919ad3c7678e90ff198d3c768248cd49dab3b5487f8cc29dab41246684f319e623b5477d8bea9dab440c5fd4f31a202302279ccf391e623bec5f34f31a2062fe279cd101180d3cee79d8f391df62f8a79cd10317ed3cee8808c049e873d0c79d8efb17c13cee8818bf49e8744046014ef99df23d0c88d8ba69e8744145da4f4d9e9a3d0c88d8ba49e8744145d94f4b9e963d0c88d8ba29e8744145d84f499e923d0c88d8ba09e8744145d74f419e823d0c7998ab31e753d067698adea1e743cc7a08f391e622aba879ced315b93c9679290f31daa3c7476c8f1b220d473e69888371a6547363d984c50af245a27ecce451fb13f467e88fc89cd3237c309848f1cd214fa7abc8e706ca3d5a8e5ceb70176027c04851c99d721a34331863ea38f3ad41fc83f2a1cb237c2a590e4a38b3ad4028804ca387238430d9110a3831e743ab8292a1d33ae487450e791ba153c87350d99d6a436281bc8e7069240da8dfc8e703f20d241a150359d6e40d2812ceb500ce013285bceb5216d3f3e404880b1f9e409282dceb7017202840484e2d888238b2766cecd20b53f367e688dea0df1e7483751bd9d6a40aa76bcecd1dad3c0e78188dc9dfb3b0477e4f619d6e3d827bfceb71efd3da67b488e6a3772a242508a86a37311bc4b08474a36f238480f891d030d3e667cc88dc9f171ee47c54ffb9ff6238275ecebd00e946d62a088dea367151c46f51b18682239a8d7c33b11cd46b61a188e69d873b0c31851ab8a86237a8d4c54511bd469e29788dca34b08b447151a39d7218fa8d0cec71081467e760867ea33b3b2c1be519b8bd623828ccc5e711c1465e75e8434a32b1c9c47151938e46238a7bbc7911eed464675c81bca31f1c94471518d9d760f928c5ceb70121462611588e2a30f08bc47151858462238a8c1c23511c5460676282baa2ff08cc471517d9d7e13ea8bdceb5009945e67598030a2ef035c46f51759d8207628b9cebf016d45c675d804aa2df0c24472516d860a23928b5c30711c945a675b84baa2cf3b0c0da5165861623928b1c52b11b9458629288dca2bf14b446e515d8a4e23728adcecb1191456643388e6a2af21ac47351559d9a23328a9c86311cd45462f688e0a29f21b4473514d90d2239a8a5c86511cd452619e88e6a28f061c4705145831223828a1ceb507e545062f788e0a27f1794470513d9d9a0e0a89dc823217e1f52885c3c111b93cce799910b15222a1c2508a88a21729d48854fc7990a3f1c643513983ba078c755513791ce22742c090c8a26b17e42038470a09f0ef482751339616154c58651318f261a0c369512f85923aaa896ceb30d0a0f341d74f0591be152c782512b91be3d7c865854f1d6144a618488e4a20f441c4f8510ba21629f287dd0fb1aad449e87d8d549dab3b5450e50f3a1e628b2892c53f11bd448e04080f721dd44860938917025543be75a820321dd447e5af85bd16c144766428743190d446e5ce8627173544665b68b5f12562d8288bcc310dc230ca88ac41f00ce169a889c28d12220a52888c4530bc9443e7cf82050525438e7b790e31d61443606c88de9c1b21ec43a88f29e5b07d41494f679ece239a776c29905560a527c6c41d1f193b76086810b1d553bae15a8ee9883a122a82ad05511cd3bbe46f84e31bdd3ca67108e270d393cae75983ae9dbf133c46e4edb89b616dc2d54ee78df61bdc7564ee584da09a44785109a2123b947738edb1e6a2ae476f8f2b1e523bbc7748eeb1dba2a5c54c8eed1e5a2934544845b14353cb65108a391e5a2934544847914553cb65238a33148a)) (q (ReplayFast.packedGroup 6 0x400e14f88e30f3a2394801930724754bfe97f86a6a60f1b7c9834f0391ba152c2638f0312ae469a99ec30d11e14bae47081a125d54cee2a58eb0a67315348da53379a2a345c8038cfd1a014cd671f8e3709194cce6808d10a6632c2c0748b0ca65f2d7c2e28b60a65b3194879cc79191d3c867b790df1e413bc620b85a69e673ccc77890f2a657304c61253299616157c5865327882e3ab2992c8e300ae09bc8075323990a09d464351a991be13644018e6323514c862e48eb0a63f3b8c79e508f91be3bbc271908ea63b2c2c2ac8b0ca6372cdc59f531986960d1298bc89d25f94c565af85c916c13e9e6428fa7190d4c4e2d68e570b4d390e8548e4320214c4632291a2a61f07840ed8eaaa61b04040818eaaa61703d407b8eaaa47748ec46f5309878a1b3a983c3bb10524b32982cc5d18c94b565e28655178d4c0e25e9168a277227c20e8f8d1cae16b297ec8e100fe239c97e913b11ce238403f9303055e4b52981c8e111ce043408592fd1c02380c7b788e524464b8c889513ba35e44ec157828d03be239289dc36306ba44ea847ce1d235144ee7008e0311c201fc7b792e305260a6c150922511ba0eec35088292276239447091b7017e0644847916ea277237c1e384e3106a153c89252e38f3a0f147ba5209a4123de49058ca7241a3c7497152f18b6a4bc297ec8e711c201fc97e91af22920d941b488a903264aec1a590bf236e238c46f865309c620d42d785a71c7649043fe865d1d6244ec46e53019d62438c32692ff92ae1a9297ec8e701f2238297dce3d231d46ce46f854b236644947709004a5f316dc94a52f7a2d23ab297ac1a7064a44f2979cee111b94bc62dd88f2a5df31f464952ed91ca077c95652eb817e3ea2801d22504f6400a89dd1490992208c89d89970fa54ba614f828ea5cf193c35152e590463db2971d21119ca4b6c970ccf525bf341468a52dd817e237a96dd0ff220e3c448f38ee320ce3cf296cc5b91d61465e2dc9196a5af069c47852d5851a07840ed8edca5a70a4c498828ea5a313f42808eaca59f2cfc5a950e1a4762392801c6df1c02380c80183c70d9e20ec8b288dd10524382966c6a113061a8a965c8e506364aba852c3cf21494b262dc84150b594b1e3cb841d079e122a962c3fb22854b0e03f829f05254b063ea8e5f0fb93cae1d88f2a9ccb399472c85aea0ef12544b2848e9c471a7c71186a69eab238c7aa8f63080a41da95fc3b9093611ca95ec4990826124295dc8e701f24ae61a69148a56f238c329888d20214ab695688e4a56b0ef4411869ea56710648a152b18efa0ef4203860508d94abe47280bf20994ab605f832120994aae271841d114e169a947c5fd251d4aa624c840108e14a9e9209258a54b04ec0a08ef6a54749d412e52a180f201f4755529f8bee49ac2f8529d906e45aa94dc64b23914a663ed92411c4238948b052978212041c911529589b616ba949c41f09154a462fb928f89fe17c2946c8e3038209ac8c1528b906e0c643655289818e0324783528791ce0da482a521f9ede170c90f528591ce0da480d5283a27e25e48cd528181fe03f4911527f8822126424b527d87663caa93dd0b721723aac6e08122a4f314342858eaca4ef48ec46f850f22d949d620f848aa4e7237c4178551236949c6307861d20c549be804848f1c4e4902936c1a10319434636586cf1cf24342935c5070a0a3ab2934d19121d207343655267876a3caa932c2c305823aaa931c0a1231542de1078079216d498675f8f80a4bf38ec7228490a4bb141481a505189b6414292dceb11ede197436a52598fba1f6c327925789963ac292ac7db1d061f52929c7ab0f5a3ab2928c6472345493e05f88dd0bee3b848a0524d882216e4925c5b112ea16b291ec7ab2479492606e80e31f01491e08091caa48b064c03f80ed0319490e75590b923954906406880f1d6136de05f88dd1dc236da91fc0f701ea488a835c8df20d63dea91ec649239148ee8b6891f22c944be163912ea473072c8c85057a0ae239a91bc8e7069a160c863523591ce0d3407f90c6a037406c473523391ce0da48d78109020e3aaa918c1bf232148be30785f3233548b604f918aa457016c8d2522986920d1285bc06700a242da913c44b22854896153877f11c5488e0f281e71d5548863d887b31d59487e7ea85bf1edd48763d88e718cc2468a73ace751ce21fea7bccc93192a41b463c8c5b18c93b2e3ba8ecb0c0e3de290dccef1a0548666778cfe9dab337465a8ed4a1f7322c64f4ed398c231ea8e9cc6118e9476e61b8c4a9e93303c6105103981e309a882d10522053d1e5b28b7a9e872d945c051d9a3a22d3a77dcb3b169d477e59d8b549e5f3cbc59351e195d62c1279fcf3f15fd47965758afea3c7478c8f28ca0a3c747748f18c8ca3bb47748f08c76a3bb47748ef8c62a3bb446c8ee8c4ca237440488d8c38a203440477d8c22a20344048ec8f431e8e2f32880d101182147668ec8f4923b62e4a8ecd1d723b22df28ebd1d523ae2d9a8ead1d123aa2d428e8d1d123a62cf28e8cf2f23a22ca2797cf371e5e2c4a79bcf3f1e6e2c02779ceb51b363d447794f3f9e7e3b4c5764feb8ef63b147f54f1f9d6a01dc02981030099405e28587ad1d6e137c2629016a0571c241fd8eb50af6106481550919bf637dc84850fd918a1d52793c3750625) (ReplayFast.packedGroup 6 0x2d4c5b4539f91ba0ef49cf543d8102488a970d10727be4b8284cc153213150ee1009439869a0d12a1bc4c90fa950d6470807f27694cf6187933ca2332dbc88c8b4b16a550ce0fc83691fbd50c68a2890f1f5150be3d4942da482200aa15c1c703ee48c2a14c605284948e61689238a84f4cbc98a8eb0a25b140489654258eee0ef42375423a7be33d2a10c3211ded456e2fd882122b5498e05d9262a823238422c9410a83f3b7c3e9541d91c6460c48391869bb7376c0f98eaea837070475754119bf237d4a0888e0a833185c2d35417900a25cc3ff541590fa1ea4a0754138bfa2372a08c5f724d64662a07c7d712da1f72a06c581113a21baa05cebb04e63abaa04c09302a64232a03c0970245501633291a2a8071ec4a00c68924a14ffe41a8f0ca6cf3ab49109366a7fb189c2d74fb9877a3ee29fdc7a9113621ba7f2c4591f3d385670a8e731fc94fe688b8c3aa7ef0a7c10292d29d0b1a9c7118e851d614fd644e9152a673237c3099338a7e7239c0828f5aa7e31df43c188e303ea0a529f7c1f500fe0abc9b450bb893242ea9f6c48f12c6124a9f5c3cf091d4a4630d92909f6b239c1a48fb4a7cf239c44e8ed0a7d3239c9f482d927ce42c29f4c8e7069a46c48d680fd1ea14f9e7a89234a41329d479953839ea64ba28c4c44f0a0e0f2c93352db91c64b6c8c453b991c6016c9dc835925b724dc8d253a3869a46928c9c77b0f0223ca9adc8e326b6464a8e7d1cf1a0e485c9d192daa703473c9c09383187e314c61d9208a7cb473c96d520ba702482a76ad38327023b5278dd1cf1e3541269c09048a3d743e48f55105a5aa441279dd2d51e75475e87c8f2523ae2e0279cd2d51e7147de96a91f69e8343e47a051eda1f247b2880d0f925aa3c9488051d9a1f23c948ec51d5a1f23c948ea51dd9e4a4b5487c91dca2373c9487c92d52236312a79fcf2521f23cfa9f1cf2521f2475c5bd4f2fa1f23c947974f37a1f23c9479b4f33a1f23c9479951d1a1f23c948e88b549e6b4df479a50ffa39e43fa789d1cf1e2547a68e791e8a20f473c883520fa706483a906d38324193c769c08f1c9db34e046568ed8a7c34e0c67053dfa70633929eec441088a3ab29edc78122b54f66051918aa7af02e405e8eaaa7ab3b8446e53d3818e032475553c39c0a0f0c85e50e791ba439c1db854f27854f46157828ca79f3ac4920865d10014f3641b904ca623198c98853cb8dfa1bfc75653c98636028477b53c7913a48ee43e923aa78b23748d393c392da430a9e0c8e303ea3e0480753bf91ca0c84061904ca77b0f3c41a86caa7772d7c0b38b60a773238c02d835923114ede4738581113e454a796c29f1e594ed64708193236d4ece44e84e30b5d4ec6471829f201d4ebe54484a1150d4eb6525843f14994cb64718c5d20da4cb29d5d2410f52424a9d4c8e10b0223846d0861712f217929d3c7a924821f6a9d2c8e1017e06848a253a39e3234529d0c6511d614e7e302915ca6e734349b98d0ea73b3c9487c8f3720463cbc8998afaa73745b44a3916aa7331a3c9cbc78d0ed94e5646f81a1272702948865391984a302c609538f9616158c46e537f9e22479c833937ea71b16a44bd85a69de3185c2bf8ef0a717424c333906310621fea9c4c6810d0a3ab29c3c5b9082216aa749ce931d2a200a9c2c07f032646da7f4cfe90521442615781f504b94df687c8ae526fa44229c1ccd90f5e336a87ccaa91dbe2aaa792cf25077e43e29c0ccb10f0632ba9bfcd711e9d4df67a091eca6f7113420b9142a6f311441e49266a6ef44cc573537580fe4ba271ace351c62122a6d6c0391b5a45e282bc8e706ca415a9b9c81d10363ac29b8c2a3054a23c29b7c2a9052d3e2620890d30b4e0f2c7c4536da64a4a34757536b8c8219648d151b3a366200a9b4c29f052d4d9e32387d4a6cb11342288eaca6c7124470d848aa57f126c1dc92bf26c3257c237535f893a127c479535d8932104424a535b92c242a29acceb1078a42f29abc499082212429aacdad006e45e29a9c2af0f3a3dbc971925aa6a3105c8de534f8c0a0ef47e4534d91ba208c2668fc2a697127430084749cff1a8473f869ea5fb0ef446e519583924642934c3c524e710747fe531791c2239498b927324d2465406390b724454656470807f0326407a934c8e100fe4bac46f88dd268e444c147879d053e238c1e79225032642dc80f80c71dc20324755883524d2434432b93351c7a46527ebcfd711bd400e46f854b09b2449272bce57224949ce47288e100fe4c5c93980bf11be400c063922325fa471420f8f22a1471e6c780878b214646328d9ce7d0ff549ce470807f262e064c80f52fb86ba0d1c1a2500391ca238403f931711ba4d1c97e9113051e400c3ce829f11c6489497d887910e6064c8db901f11be3b841e7927323664c0420890d3091a22649a452fb91c201fc1479225053e238c889879d11ca4d1c98b88dd2006064c8db88df079e46cc97d9300a693129425188f2a5f74cd497d531791ca238498b81e503ce4c2a98bd31725fa238403f828f053e21f4471500380fe444c801828ea68f077c9a2c2af22254d0e32e8efca5cf3dbc9738eb0a683237c2a584d71e154c067b79300a413313c6358c7d24114cfe7b78eb10c9e1a9a98bc8e125fa03e498b923b8f5245628d9c8df09ae46ca983c89d25f1)))) (q (q (q (ReplayFast.packedGroup 6 0x52947725583a4f2186c2f8558188e2255423a557f82ce058c757557d81f247baabdcb212aee2c8aabcc8e7069208048a4557781f6160c470557591ce08341b4953eaae7239c1008fb4aa7f239ca9f91aeaae30c74a74556f86d25502aacc3cf2ab155b60fa9284aad7508c68255698d1a1a3c7565567901a1f72ab2d35f0c0650927a3cf4722093c7e03381fb1e3d558e8e990faaac32034a07555f8cba1b42aaec263121a0992aadce791d0e505a744ce7b1d12505aaacc79d055e20d432e94171d0e1b32aabcef5282d5556412916aa397025c8e555538eee1e0c14a5209a75a4822aa8ce771d06505aaa7cecf08e142061b49080aa9b1e4c36b554ba7c230a2aa4c8e30efa101c866554786920b147da8929235955167048e050cba4904a0b501b86d207e480d55439d56019c12e5541858a083498c553f928a431aa9ec21f04c954ee2b985751d5954e616291eeaa6f238c3b890a8a6f31a2c9bc5175883a1cf285ac8011316200a955c6212555506ea0d8f811d5e42d48ba55359e962da45bf55338b7e45f26e5cdcb1d5d54c6a288cf0aa5f4cb4a284f4ba3da3d2a76ad1ed1da944168f691049e9b47b47a651f5a3da47d277cd1ed1df144068f69100a23747b488d552d9c863ac2a95c87126bd54a621e87770ed9485e67e92d51a0a485c9f295279e323452a92c8e103423ea2a91c43f258d54863c990d0a39b13748e6551f91c2142c8e1551d913a13848d9551b904a39fca8cc3bd11b9545e7ba83c524b554563be83bd08d9544e47388830de24562a88c1df064240a2a87c8e711861c0c8a9531b96da446488f931aa7fb3ec484293fcaa1b3dbc87183bb2599542e1a58365041a03e41a2550986b2048aa83d0bf10fe048aa82c3c929b546ae46f83c72355540e47093a5121e4baaa80cb0b0ace2c32a7fc8df079e186c86554fd98621ba461952c78c424b1aa7dc7fb132e1ff2a7ccf191a2153de1e3854f236953d67608eb0a9e704a409294991d9e11b2a78d4990c4e45129d0c3c9274152be471873f295d53be6fb8dfb09fa130c26e94d8a9db1ecc81a54eb91865032a74c15702a223c2a73c8e101823a5aa72c5790af63ab2a71c4e122d1538646f81a1017e3e428f6cb8d29322e2a907d20f23da537c58151eda3da2c62a6fcb0b161a2bec4908af8a9bb311c1088c44a9b7111493e54d9a4424bdaa6bc20125d15356266865329a71f4c4cb87d49c9f20dc8264dd38246374c0924e339c66393c75654d1a17e0ccc8ab54cf8d46255435354cd8c4e185c8095363883a4d8aa65c7d7130a1f6aa64c44b089e3ab2a63c7690d0e0a3aa62c0bf0319530e76e945b2315421647090851f6153064529154a97f22a41b287faa97b237c1e793a0a4db03b493654bb887617c2a5ccc8f1922447463891d2a96f23840c990b3203d3fc63a38ff0a2bf23742a584c922bd52d620e94b31f9e418c3c493eca967184424e8494a963016c09154af8ca24d6aa56c8e1032601fc80f54ab8c8e4ad29d0c8df0c423bbaa0ac87d24824e9ca0a84c9274152a616882d328cd529e3cb9272a94b037c0738f80a9472d7c0b18b60a943238c8bf890b230547be473834b236147ce8f991ef16be2d845ab892b1695527e85891aea93b21fc3ea4f318ee21be43b651e388de38fc2364fcd91be20d47e650f99b32367478381c7055e0972792c8c3203d3cee04b905aa7bf082c9e8526fa49a3dd47b7921f09b616bc3f787eb1f7549c6938926ea1470f1485152a386d24a8a76cced927bd483676c920c9e973d2c79d520fa3da2c6a9efd3df241d4b569ef8cf6a09341246458ca49dab3b5496a8f2521f2478a79ccf3925aa3cc460d549b9e72305a9f0cf391829412682493e09e3b32a478e54678102519aa4cc60d11b948fe0c9923f024551967019464a34719648d1542ba2723aac897942aa92f064c03f80bf24d948ae471835924554de62809378a787380c9e153118d024c429e4c0bb279148ee91d88e6a78f4f1c47352e3855e4b8aa4ac43b0c1e1274247529b8f564a6a93bd27711c948be91788e0a43b1c1c90e54938aea0ffc91354918582072c9184ef39b2a3bca8cac1dd2329500e3859402a25b0ed489650e9858e07dc0df90e8a86350c4470526385a6498aa47c56f07ee103c8a1548d820602041079024a5074a0c470523d8dee48f2a45d0bf1096431a9c7d38f161947868f591e0a91307d415781cf04c5453e44d914ea90f23741de88231f855216441914ca907227c8a6548185a20b4c755547f8aee452aa3ec315063a51aaa3dc8e721624522a3cc3b90d4951de8589190a8eb21f44735473a4424562a38c8e70de2226c91d519585a24652a37cca71e3951b61e78deea8d706540c788f0a8d30ef434f546781063aaaa32d24109961f5aa31c4c522d15186406865f0ffd517e8d98eb0a37b0ff48de51ab8a9e46aaa2ec193024d516e16582cd1d555166040917aa8af194c95a520ba4164832a2ad11d11c5514e6479451a7c2328c8244dbf961603ac5864dbd9b7a36fc093544f88e2254c239533b8a9e4ceaa26c6170be1512e2bf857d1d59468e9298643234551266188935186543ee87d8ed4a88f093463850af8d1642ba8d8c8e7229224fc8d854458f260f3c367542191be02fca1054438f26122aa20c56f08364b126ddc1231b7604a2a1fcb4b223e) (ReplayFast.packedGroup 6 0x37fc2c294eea34737e46fe91a29e770b0c07a8f3a9df33be479c51f5a3ea47da7a2cef923ed3c467888f449dc73c4477155a5ab4a4802719d5a518d556a6ad28c68a41f483cad44f4d970a3d32ad3cb172b4d516e079945aa93f527c473560fac1e2382808d01111c5444688888e0a2c7458c46e51dda3ba238a738c6ef1ce1406e80d88e6ab172094ac55081a102239aab7c0f32add542e15f950aaa0b1434a825511aa222392a32ce0728c9525e0769496ac5f58bc47056038df6580aa31c7ad28c556c61fd95b0a56f4adc47151898d0a46229e4d3c911bd49762be87ad09c24972a48c1f729213c3e1e88f0ea97352e49964e139c2638cab28c4e1283142d6100829f25a5506620e9418ac9f593c75892411dfe392c85a564f901e135485a564d86964522b25cfcf2482100cac051058c2e446a9f1d3e322093af602c8ebcac9315ac2f8564796d23d0ab19cf63248258cc75855c59c0a57127a5cec12131475e8eb8f4aac8b13842b685aa9b5f36bc4025643a71a122c27096419c223ab2b1fc3492361570e85d95c3217958f69018c7d2416324ca378cfd19da3c6496f563ba046477ab1cc3c91bdd58de6808d151a224c7e8838f1b263d58d68839126ac67197c328919eac63229c20e862109c64e32879d0f31e3958be21d86172c1d58b688f8b68a0cf42ec86a8472a05b188481651279e263c6c78891271e8a419c7a75493882e524ab15d24d25f23ac2b14c9631db554fe454889d11ce0834a9f4e259c4a386c8925627a6be5602a5fc669297d5896a4c901eac47203432e8804a4af495c867562191ce0414a9f561f9c16381470493cea223185c888561da5aa3412a31c56d28c556be6188c3329fa56bab0dc663277958661e293ecac2f42ec8214e219c4211b2ad5d49922894fe69fc95aaac2b3094b045593ab26412c5b45381983a445c9c0557daafa239aadfc8e706ca56fab09cb831e99584668688111a1d583e2b585f923353edeae990bb1f6d583658a95a6aa873c1caa1560b80ca053ab01c3ff2c05582661d95aaa38f103c8e34f019e024902b03c0fd01fe3aaa8b3c19f22cd58166328c78ac0715bc9bd4e578efa395ab00c4db101e132c2db917cabff408c5a055fd9d9e3f22afdd0231df5571e20895c6abf3449c833545b86d2516aafbc06722454f9661d95ab18c9404643e9010aaff55fc7609426a70330949c055939682564a9bfd4231a8e4dfaac9cb4b287e2d4cac9545f96fe3d2a98cca6114ea4ebc8ec537f9a0a3454883937ea323071c8c8545ba8b64c628d4d1a928bd4b7e908942325be4f92afac66904b9395e7b78e56abe70ee4350534191be18549a051dd8ca621f472151638a9613248b154f7a9ee237aa5ccc6718f252e48ee8c8ea8c71384a3155f18832524a8edc2a123393d267a491daa62f083498b55ef8ada15bc75655dd8ca21f7aaa3c8e70402551a6e7cfa91b9e407a9a8cff726a15786af0893d2bb93f3646f83cf1f9957b604b918aabd70edc24d91b8abc75744af1512b9e0a237c75883c322553d6e1068f5aabd306740c79144abcf42ec8dc55e591ba153c1db90c2abab25d4aea55e3abaa574a710ce2108e157863c18773051d577e3ce95d2abbb1e0c3b982909ce3192473852b7880e4adaaedcedf231557663cd878b20c5575e47080ed27494c7e7899127263d57567028e092b81574e9ab9358a81738149ac5323990a321c991940b1f4d57467018e072b81573e1fe9350a023194c80855cbab96462aae6ce031c0e132c9d355cb825a04a2ae4c6512acd571e7048e07217612544ad9356aaff2d7cabf8b60ab8b42ec9e183c32b87259424a55c1a4822014849865d09b63ac2adfc20d20a946d670d8e25236956f626d9092a573239c10092b89caf4b341dc90e29cc3398472b55bb9e0e0a329e8c2110df24f42ad1d5a31d6156e622383b308d9545e7b79516ab6f39ec40055b58da2256c36a55b3879649f2ad8c56f26a156be3728eb0ab5b06747d851dda0da316a76ac5a10b3e1fea98fcf1120ce4c7aa7cccfd1a0253e28f3d1e720cd55ee8c59466a75b08349a35217a5622372a52d4a5242d5376a6e93ad2af63b528e7d4a5239d4e06a6e94a527014e76abd93ad27394f96a5293e4a3b753748ed51d7a75a55ec8eb5201a9ba480283dd4dd20f547669d6957b23b147569d6957b23a947b6a6e957b275a47b48ee4f3fa75a3cfa9f1d3ad2af64f8a797d3ad2af63cba79bd3ad1e6d3cce9d68f32a04755ec81151d1aaf64eb48e84f35aaf63cd29bed57b26fa2ccc5a44f11a94a3c42833d4a520cd56aea6e8c4eab5355ec59755a7aaf62caaad2d4dd18a55166031804f28b14ade3be92b6ab47197492d895b0da1568630b90bb2b3f3edc248559d8f2e0f2c365559ba7ba5102accc667100946b647391ad125245227cac46d1f2a11541465597887642ec23b4db589b2203c85a52d98b6e4b6288dc43b0f2e4af49ac5101aaf653749d6910123b6512488d537fa94a47a49bf4db99b7236d48c05595a0962d2a89fc17d0c2e44fa96dd0bf2b224b6aac9cb6b166e3beaac8c87d00b6238aac7c15f11e13d0e7a18f4aa8ff239c43f947eab1b025ca84558ba17e0b9432987dcab130adc89e558785ca0ba48d25585a0125482a9bc6532a6d5126a248c1ca94b35644548d5aa2332d6488c5249a492)) (q (ReplayFast.packedGroup 6 0x13947785747899a52728e4cf711d5a3e7c8e4574590fe1c0c9fd51c3a3862382ba1c6172719470e93c91c2ae8320dc18c83210ff6137c46f573f89be4bdab1accfd19e63404a7c8d172c695cf63418f30aa1b1a0ca86531b967e2d6498d561f906a587aa9ec21d2a795cee21f828ca9b337dca6c562da41247ac581960d16824744b169022ae730b4c16892a09e07237427f8f02ae6f0ef44118530a18b107c86257358c2e44eab35c77d2cd55cce472831b059e44a2871d2411e020f142474e5f8faa1f7472f90e2a7033074a4d9380a8f31b7ca3c5731a1223ab271cce3924955cbe85b96f8ae5b1e5c209873cae571df4716572991ca0af479d9727a4464b2ab7cd12f2df15c962e0921eae47239415e831b22dd5a8660596a0ae43198c9284f519b2a3d44b7ac05522f54cc65858b0d11ba44cc46f93312de94fd6473858127e95c7e950829f03ea0a3aa87c8e71136543ab8ecf8128393d0e47080f72769565633387970d95475e44e84110b65564e422884d2125408e90491eb160658348f290232b262cdc8ea91d72b2a3d0ab8dd57701f24a0ab8cc3bb27895c5e2299648ad4f208cb5357158efa0ef42355713817e45aa947c61b251d476e187819b23b5538e7b894e2ae23131cb3051698f7245a2b76c6272dd9592630b9648ae1f1944ab0570d8c2e1604a5d570ba176513a8c8c20b232159b637c966cae1341ec9015287a1624a1a9dfcd9b1b3a0b649df57078efa208c32983bd1be55c1604e8eaea13342640f994e8ae074a841475701a652540475856e9a4d65ba2b7fc4c9101e433a96bc19d25ad468e8d18eaca86f157c8be4f5591063d52742c65310fa5a9c74283b5244250daa2bc77d28ad535644694d4abcf10ec2fe90392bcd374605093c91ba245daaf3c5fd2bcd535641194d4ab130db4ac456fd891e402478051cb81de472ab7dc49312d21232b7cceab2172472ab7bc77d077a37caa5dc5fd29753ece41184c30f663ecaa41c8e70b02520a846d08d024a3b3ca8a56f581c23abaa42c8e70aee52126e4cdc902415bce2fe843b1ff5530e04a809b29855bc67709028addf114cb775165904a4592b77c56b0c2e493ab66c0c32d995bb627285371ded5bae0b281611d5d5ba6261915cadcf347488356e5a4ba3ab2b71c6c50d865afab70c5a912fa16aab6fc0ff23895b76264880f0fb15b6e85792b4adb3132485d56d7aaee03e48a056d586c623c28b8c08b22e13c06404880b1e015b4e1b19588ada30f4424551998bee54ec8cc4ee98c2e3ba2b67c0bb01fa0284af6530389aa4c0a9dfc321277e4134b66c0bb1d555b2e1578296ad9303740718eaead8f15dc2fb94fc9b5349046d452e38dbe4b8ab62c7b726215b0e8a6899b229553f68cc896922a144de47387a9226d47ee60e91ff23f630c461994fd18521b949f094272d832da47a656bf900a25d440056bda4f242a2b28c8a72ca148669f09218a2e7056c8b9538198524e02a6cc4d3097e5362b5dce751d595ae670184cb2cc15ade1dc849b08dd4e066389380a40348042708f58ad6b185cae956b385360aa4149567f8d0615acb3f56b1a93211bab57d30b298955264c79548ad5b30f4ad256ab94c229d498c93af2d533d1c88f93e2a3b34f8c8ec911f1e8d4e066059117182630f4ad29380a7434e8446f56a78ca61a7ab25d64b0fb9423e3d4908ead4b05f4041949ead471ef434f569b8b4e5a6c2d7519183b64642b50cc1d222e3d22847c89d11be138c79193b3211e5a6e71d969aad3f1df41d98df2ab8b5714758569d8b024562b4dc80323663994758569983ca0b1c8b65697a61652dab4ac3cf2885476e1aa91daad27230c7ee536f85364dbab48d5770aee46bab47c68722d95a362b5859524955a2e21f94992b015a269c49352ad0f105c245568581e650ea852c79721495a0e1e79008aceb59d47dd50a9879a536a721ce431d0a42a2730ce610b5d5a0670195c4acff1e4c30b924d2cf93f762298fdcacfb3dbc92d83c51ee93c766478f1cacf707e495d4e9791c2519c74b54b9a9723c72ac2c8df0c361e4cac2563991be186cb1c56798f264ef2b3bd49b185159d63309278acc7598c46f4e8b9d16122ab39c8df0c2a14341e48eeea5ef49e497b54c191821e54a605401a4a6500475655b78f5e0b14a3295b6ace3226c4559014acdf49049298802acdb21f4a754e5ba4823ac472d94caacd7100c3a0872a9feb0d340fc8ff4ab6f56dc7585669a0f656a4b1e56679d5a494c26287d4accb42fc43e91b0acc749e475683cd0c2a3bbab30c56b25b21672b2fc4bf22d1597682a88a909c653eab2dc4e323653cf644e95d50c2e5744ae9559991365662771cee31e79587e2719200abab5754b0f565991c215ac30a9140a36b46d4758543fa87e517ab2bd2b912924052b2acf3323c948666149007987a56a2afcc20d2bf1405610090149e370d3402d8126abf30d948d74f4f879e1884a534f1199e6340468b91071e263c447a795f91e363444689900719da4862b29cc0b2b1d53ae3d494eaa403229c33394faab272cdc59f91df2b2547de63f8c92ab1f440c88b9608a24f344489353e3966e47547a3959527c543d65af8b6121ea563a81fc2af207d44fe22a9577227d530e6ce8d9b29854d466fe8df526a14fc63bb93f0ab671a1421c95b29e73238407c94aca9df) (ReplayFast.packedGroup 6 0x7d4bb854a78c4e529a9ccc4db100d49f6a28906d191d5eee34797bb0ed649f41e5926711b949f693e97bb0ed622dc45e939911c21c0c3c688e50d1e38440658e68a51707d49b44e698cce1b2c0ef86d70db21b7c36e86db113639a49459061101e136c4034e699d625cb6b9684131c8e124a945c6cb06424a2c46f84d91cd24174819527daf761dac45b88bd273223843c688e511363acc41b88351056237c05f927d1c225ef41458081279a418485894a92f7e226ca5a57bf9ee654ac9f657bda7321e3447297bb0ed649f470897bca96b49cca5a85a521255ef6470883511be02fc20e848b0c4e404a93ec3cb24f95eee381878d0eee1a3c6fc8df726ca1db29ccc8c30e0611643bb9398af7306fcb7c57b78a0e499a75ec0651d795ed60be8171024d5ece27280a50b4d55f647382c52af93b46454836529f5384e46e926b22b94d0e7b793431d61470e30a90acaa43239418d82cf22dd49d6b8388dca4cb4994af6567991be0f3c41a8f849f475574131841f0c2e3e8a76bc8311dad550e3c9973cab7f239c16795bea5470fecac04ed78f363b5a9c9c8df06364e4abbed77d0d4d3e6e0ab8f9aa27b0ac489e4f9b85fa3e6ab6ac35d2da94e769ce88dcac9b5934473527d8d0a49f2862c43b08061df424c9759877a17f423b50ef9ede3dd285cc79d03da3eea6cfd4990bf2407ab1ad20f15ca3d02b92c8e304e21d4ab16c8e303fa1c4272fc825062156de16795b69c47388c72f55cb924e572ab57c07f2d5d5c16b8288deae7f37dcb9f55e7abce2372b42c2cf2d09538e6fb94e29e5f3cbcb164dd19ba2237ab5cce0b2d715af607896bcaf2f17f4bcb5771aee2238a752cea52e4945a62c591689ea303fc7a857218f565c82a02c7ab28095c4eb8988e4a77f4efc47256c7ad8e2382947c43b251d530e6cb94c2ade75bcc47056cf85aa5b3a854c50d2151405680a88e6acaf595c47355f9abf2239ab4cd69911c93c467889634a0cb239c83291aea297239c8ab89932295397672e88e69ec3142c7b0537b8e1a4dea8e5c2c9239553f6a7e88e0ad8b1bf4b6255f18de657c28e0c7832381453e8a788e69b47368c6cf9330a467369c6d29330abeb23842bb85f929f95ec647297b111be0a2c0f281e72bea079c0f28287051648cc0f381e5217243ba919c8e724664a5c858806722f63b3c85b8fb911b957d6470930d25d543be8778eb70d0e230c3c995f51f3e54a2afad18911b943be14586872446019c461879308a63cc487788e2af630a2c34388e503ca079cbd8930d2bea5d6446183cf0f26114c8628f3111c65ebc75b90ef24455ebe46195052f5d5d66afa97b111ca077c0f381e505060a1c1458687214a5d641b488e503be57d40f381e52f624c34141828705161a1c95181df03ce0794141868705b2550c3349678a5470d1495193d300ce52341308ecf0446422a951d30d1f52189c1e78793277a19a4331954325463adc9b25759879e1e4c9de86690cc65d643139275261a4bac41a83cf0f264ef433197590c4e548445491c3089a11443b3876b1c263b428e1d0092a2e400c46e55218f2654847c29365201149d6aa1825d1d6e4d9493a5759a61a3ea48a393d311ba526475a8067291a5d64891811f02360464471843d211957d647281e72f62077c14182870d0e239c9f983692162019c3c990a52bea4ef2bd8c8e503ce0794143828b11c25ec44739233252e42c4033917b1d9e42dc7dc88dcad7b019c87757b18f521a1cbd8870b2e415ec647088c32f621c34b5e91c2af63238434388c30eee3f72b5ec6872d7a3f1284fcfd5213e3dd2bd7cf9f2a515eb63d4887f254d5eae24c849b09c650bc416883326bd513e24c944eaf535b3483455cb82d605d4ae5552b90ee54aabd3c885111223ca6e5c05b2ef15dd688697751b955b0eb6188e6af4b1a1cbb257a3906e1b32bd0c4991c6e124ab52c0812d495e7e473960725715e3e85d978eaf3b1d143c48feaa5ef134425f92f6af37488ca6b5799a1765d82bcbd4992bad59067269640af2b1a6c7b7869923c55e4e32a91a4ad0b0d9cb42579189924e9abc7c7330e6e124abc6d0bb1d62104c249578b8aee21fc8ab5789a4464082bc3ce771cf21a8abc2d43d0102020ca33912f24615e0e46e84c1273d5e06471829f00a64692bbfd2bf1d615df64aa86a2ad5f064cb57577b8c4a18448c9577991c60d3410091a4ae0b41ac886803b2e095dde32a917eaeeb44346d98ef6aee717e4237847107721004920577180b25dbe1379184a33323742fe84ff21cd4956266887f24a9504647088c30aee50448cc548391ce230c381948313324edabb6c57710fe4562a3bd4771d555a76473889d2d39530630b883129815dae266887f0fb55886473820d2c415da6978856b24953dfe2618f7eaecf42fc1a69156aecb20948b65763a17e21fc8d65551aaa2467abb0d1b908ea11bc767878323495d7e07680b9012e48b2baed1930d4152c60c9834d01f252c2badc8a9113e46baa02c64728094dee2c3937aaeb34de47c58eacaeaf1ddc95f57558cd2199c12f575391ce15c444e8f72a2d314148b4511da23a3172742c83529f53d862c58f60ac5b58b4a2f553791c61dc443e88232a6e477474257519d9e016c7dc574f8caa528274cd0930ff63a6441588f2ae9b19540df88230fa95d2e0f894e8ae93))) (q (q (ReplayFast.packedGroup 6 0x5f4ac18daf11ca0794b7c88df251e2372ac1c3590b0201fcbf4868702fe05f422a81712b06237c9a595ed012e5d7c44e958d09ca04a476786172b8e56042d397e508fa11ec8774def91c637bca8a8097258954560918ecf2a2a17f446e4defa17e0d2cb615515aa2a23726d7d09b11be5d24962d22311c94d2e040922311c9560eb9095829f071004ac04eed906e45ba85cc4011d6136ae46e926b2fd7208c266939eac7f58fc473568987a20f3c9e4564986923daa6f3c6650ffd3b563318ed4a5671c249595705a4925c126f0c34903f20da41a24e6f837e46427cbc2af27e14a3647181f525195fa6bf4817f11ba01fc1de85fd1f2e238c0be95790102020cbb2916d08aa05c48c48e6f1bc2379cac0849b09325924b9488df251e13fcb448fc4ac93237403f85fd02fe11540b8817d1f2e238c8b68083077a39bc6f08de72b021e043bd97e92af240a441b97652c921634bf5817d1f2e238c0bf80831bc21e0cabc88e52e923d4caa988e328ce5e140df823b2941592624c849b11ba46241de85fd1ee259247568fc51dae127446e85fd0a0a3e649818dab21755a2681c900cafd74a3c46f56498cc63a748065749aebe2274ba495ec9bcf0d647678469024656341738f532ec137867cb88e31cde0d640bf88dd00fe0ef42fe808311ca45b418790291bc25d940be81711fda37cc76786552242048cac68edf1c92519c7a9915d11be3ae48d291870baa176c18f926b0532379c71594e9296a057c9254e6f91ba05fc8c497e900fe0ef42fe8f9711c605f4abc9029106e5d9422a8577251e237c96597831cde05fcbb297831f2e238c0be95792fd223748c48577251e237c96581f5077a17f4814883711ca592481c90271fe61754819909d0cd25d7cbc25649ac9217540bf8f9711c605f4abc88dd2fd215dc94788df205220dc47295532fd6025c2bb9688afd71e0c47194672f0a06fc11d94a0ac932374bf485fd08aa5922737cfed1be657941fd90271fe639bc756578391ba1414bc157e982fe237403f83bd0bfa3e5c471817d205220dcbb288e508aa17842ec915d20723b7cbf497eb2f065794aa990b9259617840bf97652fd65e0c46e8eed231205f47cb9029106e238cabc89810bfa0ef481c915d1dbe5fa42ec88bf1172239422a95530ef61e74b44807f28ce5e1475c86691d5a3eec1fd8f832b024d2c96290bb10a2215c6d750b991be0f3c85c8def0cd213948c59784abcb46241de85fd25523fb4b5b83fb201a3ab2b44d18b248e139444e924d1de25a22bf5c8dd02fe05f47cb9029106e01fc47195790bc217f41de97652072457476f97e90bb222fc45c88e508aa05c4a848ecf08da56043c195530ef6127485d97eb259636ac27295ed28ce5e140df823b29415fae41b817f02fa237c1e790b91bde19a427295ed2f093bb60be817f1f2e40a446e807f11c655e44c085e1118617f41de976522ba3b7cbf490c3117e22e4472916d061e378422a8171255a0c7477688df0aa21534bf585e100fe23742fe817f2eca4ab446f95e5208a05f47cb9029106e238cabc83bd2072457476f85d911ca1154bc18f9510a2215c81e918b09ca58e473a91b323523ab485d83f72b0140f6040808328553e562f0817f2eca01fc46e85fd077a430c95688df0aa205f47cb9029106e020c471957913024574bf485d911720204472942b1dbe0ef42fe957923161394b1c8fd7055e4fc47ca904f207a0fec2cb90192e863dc4a199158afd754241ac8ecf025211b4ac094e9232640642e590f6afd307d447157e7877a4572bf2c5c52529579e106945a9f2f01fc0bf976511ba17f41de972b0efa5bdc7cb864d24d6579abf1c667114620c440257e18832185c453857f262546f62bf84190de646f28dad4ff23695f7e756938921515baeb7597df2dd6056ca5a57dfa96a057475752f3a5e641329b6c8e306924db2bb7c8e300ae5dbabeec9850d41389e804848f1c4e3ac2794c4cd1c255046385870d11c249aca085715857a44a299ac79d0f260a4a71ece3d266a43329d0c7971dd13dae1b28f6a9c5f0d9471757d58b5e38ec2d3546391ca02fca884e499dbe3f0a914c2012451539603f808525615f6e47297d710461ea443f84cd0ca61f7cbed87830dfa0a7c20390cd1be60ed41dd93cb29ca4904724859d0a32518abedc6050dfa1bfcbed8eb32faa237c968883527415f6e41187a910fe133432987df080e5f6c4118653080e5c5437c82111046194c37f8f6d0d0e4e241478f8b00fa5f5446f5715ae2a1df479457db901a1bf4a7292d90b395f56bea86f92fae238405f807f1fd20794becd30b29595f5641187a910fe133432987df2faa49041dd877d1be55f5e9588605080e259cb8a56a7876a5a9abeac4cd0bee21fc2028e091c0259829a6c8dd077a4d32bdbcdf5215e5edabe9c8e522724ab2be8d24d25f23c84ad157cf91ca44e4826538581f24e12a26c58128995f360cb919caf97503c46e57c98f261a0ca944fb18c4e18547d857c7904a20dc8b757c59152138c9c652518cc24942be1c8a9113e41927dac8e70402239c76e8fb4af831a1c8345733904a5ccaba3c8232e8d52d618b831f11e15efe36f8f74af7b077c81f505d842207d49e388e2a6131b7c984576384025d8a830c5e10bb6452abc8d7911d61529ea538fa89cd320aca954e1191c6) (ReplayFast.packedGroup 6 0x28482d9689104a0ef476f86d322c23f0cb938f6eafc33d6444e87a9220a4f343ff868709ca136c91690eeae4f3a9c8865105901a4412a91c4552fd205f447395f92362083485f91af11522374b95c61724ba208c8c4972b24a63ab49c495e30c8e5df435992c12ace389ab95c3bd0bfa5cac95c88e2a95f3d6c4735461af5a1264be15105901e574a7acc7a91e79425676891aeac9b3f5443b93daaf7f0f14bdf555b87fa42ba744c65f1d12556c77e57c38bf23e0a743ce872ef94b1e96388a70c2e5f0cb26909502fa11547ac91050f5a1384a3052c788aa05f484a964d2f864b1ca57808102ee2394a9196892e4e237aa57c61711c6570cb3294aea58f11549d08455258e5f840be90952f86238c37a86f1235e5d6c8308617010659340bf817708aa48b47ac83cb1d6e3d5c90052c7a58e237a830c4e5029a5062be1c45502fa4254bf097c320c205dc0bf952327420f4446f8617083a5ecc77b831b11c95f9ebf388dca0c341840be90950f524194473893f25754186830914b02fa4254be197e102fe05dc22a94192556139446f91050cbe5afc91693a0a0c320348824e1f9c3e1b528a5d14b220b5934882514ba29605f484a97c30cb63824702817f02ee1154a9193a111be0f444728f9127561ea440690609ecf1ea4b11535b91ca0c649ad50ab91ca077c855514b82fa4254473836920c94d6e0ef904cafc31154b2685d12fc215f40be90951eb3107447193a11f6e0f2c328873f1eb259949ad57e1a12a05f42c088e7069a46c26f3c617083a4c4ab26c8e52c9a05dc22a952327420f441e58de70afa512c75c94672792136cbf04de7883a185c4539312afc3203cbf088a724a6379c756564dac9a452c84a817f1ece504c04088e50f2e0f3c30d8ff908324944965904d200a432c18c9674a297425485f914b11be199c407817f02ee11548a4899910ee21c444d95990ffe3bb472a90770baa383a8a4c667212a05fc0be88e7114e45240fc88e301064bb41428f65279a3adc8de8805271256728a5c667114e452ab26d64d1ece504c84a97e902fe02043cb8ff90832186c1e788e524a24b2cbb2900529fe4304286850b26cd494647286872446541475b8ead24423f849285413a12a05fc0be817711be4b2c472939306363a9c8b788250102488c9ec8edf2826453e46e83bd22c13d9e84a817d1ece548c46f8285259559360bf97e9212a59344078e071c06226c3d493ab2b32394cbe393a6a2971364742538b8d2e384aaced59d24a5593684a817d1eb6239ab2fc4d52cbd4256472909505ae0b64a334ea78abe2372830c80509ca48b2a10c3d109ca14e4a10509591ca42543d7817f02ee115447390610bb222e445f94a91d4d36ee6dd97750251383e4128e531c1d3a9e473889b0f2e41dc95e8ea91d4e59349c584e5245a49ca830c8e711ca42543d7817f02ee1154a54906110ee21c430b9076a0c3239c830914b229e56cc2c58fe0a0ef226c3cb86671dae4af4871964d0ffe20ac272935f245a41da84ac8e5212a239c16b82d928cd425684a85d90bc22394a5488df0f5e115444d88b9117e020c04090b11ec2554426c978f1cba0f3c6da555191be2394a5487af27fd5e3e44d8fe1079241dcae1978f1f9e556c74495509ec342542ec85e12cf1425647294a911be1ebc22a90951bee37ec26f8083010242c4473861b11363d842c59461097e452c8a990bb0f8a3b546f8509591ca52a446f87af2fd2115404180812162239c30d889b212a237c30d968111ce226c38387091fc249e41e490771ebe36d424c95451cb542568a791530bb60f3c6dac8df2d02226c83b8f5f09324904a0b865f1d6236d42aa88332a5548b61e888370a763bda861c7dd12de1f62bc7c65f2f1d3b5639b8733092159363cb90e32b315de67679778acd330f4b34540d89360ee4bb04db1877a3fb2a68c8a929a137666ec8db11d555fa6bf488e5058e0b24a33558591be0f3cac257e9afd21a1c0bf817d281a17742f085d90b9e56ccb2688e5287a23741de80971dae462c2728ed5106a20acbe388df2072430c82d922d113a3bc4bea85af212a3dbc7338e9f2eb93b568c584e51d6e51b482d922d113a3bc476a564dafd20a140be964c9dab169c2d78f711daa3ab2a36d46d11bd5036bf4828502fa5934a0697e902fe05f422a88dd23122394a1e8eb7012e462c27291ef104a5f1c89482f52b1a15dc94888df245a227477896baab1b05f40bf97e911ba2394a1e845500fe503404b918b23de209489482f5104e207cbe384e523123adc9e588e30bfa05c4ac685811d9e4a3cac088df20325d24b5d51ef82fa05fcbf488dd11ca50f422a807f281a025c8c584e523123adc9e588e3077a17f4343817123de462c27291891d6e15dc94888df245a2274778953f1d5a437c736977ca3df56342c083591d9e4a3c094958111be126424d922d2e9254fc75685c520195036bf4940d23de37baa06c1df11c954fe30b953f0b5d47be03f97e90ad602046d8817f02fa11548f7940d2bda139474c859b0b2a5b0caf3889d0c2e16ba74cc5f92b02127424f8e98a81b5fa4040922311c93a6646e95ed09ca3adc76b934f251e46243c088df2e923cec44e8ead1ee2198c74c940c9bdf01fc04097e902fa11540b891ef0b0237bc0be91ef2b0617f446e55838b020204bf48db102fe)) (q (ReplayFast.packedGroup 6 0xca4b695137a26e3fe479e91fd113a44dc41b84e30d8653ea7fcc8df0642239289bc08102fe44dc41288e503be45aa89bd1371ff24fbc3d791fd1e7a3a8c2ff85f52bb25b8a751cf3d0f3a4fc40bf8ea32f66070c6eb97e923fa05f40b8817708aa5adca3088e50f5e020ca3390b11b863704a5751379d465ecc6eb88e328ce239416c9136a95f52bc44e91572ece21c443b95071b765eacaa74ea3af66375c3d794671b86370444e817f118623940ef955500fe22e479e8ea30b9e17840e1866923fa5fa43ce817d02e205dc22a93f12d6e592ca3088e303ea0a54b6c880d2ace505c1138dbaadb32374bf396d9209d5ece3d791fd1e7a1e740bf84552f6622a47d18239278601fc30b94d10b9e23940ef82952aaa1e0c8a554d1a786185cbd98fa3047205c40bf8177295e0cdc45487af1e7a1e740be978b2192455ca6888e31b7a09ac6ec8dc12a0e08847fc82949bb3519c6ec8eb9052a504c110905b082e5ed409b8f232ee9504ebad88dca7875ecc454817102fe05dca5783370f5e230c8a9875f1e793e8ebd983370f5e05c40bf8177295e47f479e879d258e115482e82630c2e3e8c20f84e509c63bdc1e8935d092a126c92096e2a29722e475186c70d861b1435e8805101e3f3c24a84711c6e39dabd9c0832f6647f479e817f02e205dc8a587af11ca42c4a57889d22ae1af49e1514b91ca077caaa4f15a0c63c52bd9cf3d0f3a1ebcbf4817f08aa173c75188b911ca01fc0ef916b104a5ecc9f8914aaf67238c0fa97b2a2975adcb25c87d0ca6592abd9c17f11ca230c0ef916b1e7a1e7414a92c704ca1e0c412807f0b9e1784bf4817d02e21154471953d04425adca3081231dbe5f9a8fed1fd02fe23947fc8319209947f6a5488e4ae070a7cb8151f9a3f247f4a248c28a4f30f3c41a850b24f21e4c33195690d9552f641a94bca4031e743c9820d2369479690491e4a43f10743cb84969fc717e4203888d2d713a9636e86db1d4a3f8c90f4f579b2e3674b034e4b91524152af9c7770d064cba86fc5b721be57ca997d32f262a39da73ec1e503ce581a877c68721dd39de7b795f3abe64cfa868c64f101a430abeed4790dbe0ee4bee51b5a446444aad9cb032c195976a6496871d593a6eb0980f916e93a364718ee528393a867508e8d1d3623ca97bcdf71bf637fc2c592f6a01320dc979550f8f52543abdcc8e32f7248aab2fc05322f5395672a8e6321253fe60ef88e4a0bf42ec82f53c38d625b8c3e1977ca95f55dc2c09144ad271a0cb49546d906e51b2830cb5716d9585660e91172c29415e47381f920ad38be2648f6e9e7b239479e88e71c5e0b6416b94669c5f3cf44738e2f02fa115483094af041a46bc30d84e326ae22a49e18ef12482424c3d687ab2fbd41860be95f91e7b38bc79e88e520c252a47fc965f106e41844728e2f1e7a52a40bf935b1ff2597c18d927908aa186c1e79009091e5974bf495b3236a434473b8e7d2f4a392c3d997de9c971f6472597deacbf05fcb2f904cab6749e4a54861b28da4b2cb2fd43d1d6e5f7a7fcce2f082e3fe2830c89d1c5e1154b2e83cf0c3626249e19009285e136432e90bc9e7b198cb2e52db90fa4b6a717d65d0cc619747178f3d0b021ea422a90610bc21764b5a8fa12cbe105cad98eaca0c35974331865d1c5e3cf42c084552d6a185c7d084172eb62372bf0c65d2d695a96b5288e4aeb749acb864f3d88aa05dc0bf965d1c5e3cf446e572ba1623fd279ec7a91312239432e8f3d0c2e5ad43f487f91f224e4c2648ea722fa0f442d1848aad4b42c4976558ba9524d6aa05ce01281559a660593e12cd138be47397e902fa115471788e52b16020c040807f2d4a42c4a3d88a9217e5cac46e5617880e11daac5c20d11cd38be46f965d02fe05f43f487f111ca239c18d8e2f059e07e48d888e32b1645bab2ec4552cba2394b0b861b27861ebc41a975b059e138cbf088e6aeb70f3c8049241106a138c400561791ca5974b0b88e705b20b5ca33540b9c06502aa96c8a92c55585e472965d2952237c3d797e902fe05dc22a889d0c2e3b5c79e91051056585c3ff922d09b64fb4b5a952b0c9e5f2aaaed0bb2f8559960ef8f96acd333b460e9117185247fcb345591a17e56448d24f17a0b223cc438886ea5831ebc41b82ef1009585e3d784e505e61ffaba0d3572ce74904b5f57278c2e123aa1cc3652871548e71788e6acbb5974a9188df106a0f3c7dd541f9dbe507c4cc87d8acbb23940bf81df209a0c64472817f1ca22094b2e81df209a5c9ca9188df2ce6548c46f861b2a46597434187772806230c46f84550eda1c3493c96792f5d59ceb3987a9258e115475b858b0a16597c26f974128ce40cc45490f9101a585ab39d6732fd2548c46f92c108aa186c9e182af27e205f478b966503ea0a540f492c703ea0abcbf4817d02e25574110956708aa186c1e790bca583203c26c9032aacf1ea43278eff2ace3b7ca8356658f52238cb3286532b924f2c960952cac2f107cb0b572782fe077c727565d91ce2394a9188df02fe4d6c0ef820d2cb93b4647391af09c63b42b2ece4f2cb959eeb3d88e6ad13239c9f9893f20c9548e9769522a0b722a4272814d1de15f8644e8617220a201aa91c07f02fe05dc22a861726ae548cbf088dd0bfa115430b935711ca05fc0be817725960c6c343943d22de) (q (ReplayFast.packedGroup 6 0x3cd47514f178f523c5a86fc5b921bd56a661f95a89c6730fc71955a5987e56928fccc3d1c65526ea4d8c2aa7c34f848fc4deda7c230aa7a6cb6b1e99517e5b5945eac6b58d45a1537dac6a4df2907d20f168552f69078b44a3bf483c9be539da73a477a77dd39d1df547869ce8b40a41348248f051eba41247aa799cf3323c140960fa90249df34a24b6554bb8a0a52eaa83d50729955cfe6ff973ea9b31614a6c53ff8f724ffa6dec0bb1b7949fe21e927ea7df077c9f754f7a9ee237ab8ad71511c93d6e7ad88e6a8db0c6ca36550faa1e239abc5d78b11cd564643e9590ac9307e4b244f9b86a23e6a8adc88b22b54176106905caa7354e447357b79bee5edabe2c3692f895db6bb688e6ab9f1bfcae752f78f664bda913c4170afe489ab90c6812e41530e05c94c2a1531a1485454058d121c04a0253978d064e5ab4ec7a92d393ca646e85f71e515d4e3d49752a8831c24a204ea3a3e63a8c77c545b9e6647aa81acb4b223e4182a71c56b1bf6141426094e2a76f3f849db570dae0e2372b3cc8df0a16237c30d9678a9fb58a4be8514991ba215442f88610dfe1bf4108914929fa5c3481a945b1f6540d6b8694fd22923adc46e885510c21be4108903505260a347d988e503ce07949118edd297a0b143c184fd1dc2393446f8dcf1f52407c31381a7293237b488a977522f60ef414d95fca97b52f4a7e86f9042240d414688dd11ca079c0f28edd22923ecc16282932e1a02fc8db8dcf1f5237b40d397752e1a53f437c8211206a0a3434388dd11ca079c0f28edd017e3ea431391b729324bac8a48fb305261e0c6fb8861077a0a6c7e48717080651e4a85909d260152f6a5e88dea8b701fc07c80831d6e519c04080850596542ca2d84e120ee56643fd86690efa547477088e52d3250f4a3b9518aa3b0ef4a8e930329c657ac85d862711ca504cad591b8abd754743fd969b2ba60edcaf586b90d52148c966507791be4b44a5e5599906e4abca1e88e4a06b452446e88e5206a0b147d95035a29240d4b8688dd09fa237c77094fd01f2407c0ca8dcf05620aa41088fb32eeb239497d9774a06b218442f88dd229240d42709148ae1b1bfc37e88dd24d6216cb8654fd91ba218442d86ff0dfa238493585fd29f9452637f9389229147568ea96a8a293515c46e5675906e0c6c7d54f519b363d429ffc4df27fd432e7ea88f310561b526d4cda925cd40161069346a8ef1954a3b5251841a535c94b90249c831e0c3ae82929c6f38dc72085acaa332094a8c8df2aeeb52d499e916eacc7237c41a9662af6b5b1475652959ede3a9494a5413817e032c6ecd4bd11bd550e22988c32a8536f6049809b05b2462a8a5c2af1e595c7647181f92e395346638932ca78708347b55151a2a225ac8a04fa3904a1a9ab6cc77d20fa4702a32c87f0f525eb4758898528c94c463d58e711ce64c4270fce1f0d95374647388e108764ea28f1c3bd23c5592e2b5861724993af60aa826f1d794996aa9904e9ea71a0c3859720ae2b0c6cb8a550980b65422bedc8e70ae25f6c9e34e8589c63a1272ec34d059e0d12b69c1ab2da5467e7a38da32a0255fabd9d193257d370e31084dd1f195a5622684172d29573e2c395cea04b079491192a100a640928bac8a722e95eae3be9478a34320248d0554f91365db2741ce832121370641192e69baf1a1c0ef8dd711be370415e954f2f56238405f967d2f8e395abd5d54f1b821a1c0ef8f6f2f56370cbd98f75078a59f475889890c9a467c46e868726021c5438d8e5d06ca4a04aa0554faa9e366c0f388e31ea6370415e868703be3dbc6eb88df2f663dd4932868703be375c46f964b017e3742b25c8e31b82374446e8ee10c2e5bcc82b526591c202fc1e2967d1d622624776805524ca238c8078271233e19548204dd18d0e077c7b78f751ba20f147584dd1aa9e370415e868703be3dbc702925b1dda5f1cbbe8d9b03ce238c7a986870caa4104932c7832a35410647180552081553e34381df1ede3dd41e5868703be375c46f922301420794b668dc103ce553cabb9264aa9f3704aa7868703be375c46f81e52d9a0af4be38f6f2efa23741de868703be375c46f81e52d9a370415e954f2f8e3dbc3508783259a1954776831b1eea0f4491180a122ee37943fa8dd127923adcbd5964b082e191c756564b91c60c3c31381f50b4e04ec0d592631dca0b8c8c1554f8d0e077cb3e57ab8fe61fdc36a4dc19b821a1c0ef8f6f1b863dd41e28eb11dfe208c46e4dbb8c9e467c3a7827111c5370634381df1ede3dd41e281df0d0e3dbc6e08dc31d62193cab088dcaa0f130ca0794af8c8e3ab26e0c6871ede1f3c3e5977c9b871fc43f686d49baf3dbc7ba8835078e496abd9c7e90fc61b528e7cced19e2473a777d1372d955b8e16796e2a9230794a4854bb8b16186ca5d56e381f250e29b0d36108e546ae41196fea9ef53dc4b891aa9c9f23746fc8df510460ed470950659152226c832543983f250e2a42c8e70de252129c2d38511c1471698591c4aa0b1a2ca82527f8c420f3c3c9927ea31f42fc8c755b391be2be489995b29d474c6cb0952d38f064b4a89bc8e502fe44dc0ef8ea31c9e5b8c30d807f1e7a237427f879d27e2413c2408eeeadc744dc9764ea3a26e4bb446f51fda57e518289bd13711ce239416b82d928cd3fe6454948aada7) (ReplayFast.packedGroup 6 0x213c3db86631d721e6c6fc810b11ba5e44a55841123821e0421f94b32b563c526fcc89d11c210ec30b95c72b565702717cfc101760b64b908e731cda198c36f8e2f0dbe39cc7368e190d46208c46e4e2f8da25f1cbbe560f8c32583aae8cfc101760b64b908e731cda198cae886df1c3e1b4cbe38e2eaba3365cb90914911c61edc3318eb92ba220d4ad58feeaba357446fc83d111ba3f0405d82d92e4208447398e6d109e216c44e87b70cc636d49cc849929564fb40428e409bf35c84ae88df911b938be70c86a2a73349049cc97c70fbe5df471788dca7334e6492d4dffafaa4eaa6fcd14911c639cc736884f10b61edc3318df91bfe208c6da94ab077a5df43c1877b0f021b7488780851b521044ae384990926189c31286110d664f2478a55d19f8202ec16c972104222184736884f10b622743db82a90562574446e88231b6a042cafb91d71f8202ec6fc97212ba2216c6da810b2bee0b648a488e3042239cc427889d0f6e198c75c8dfd08765dec13d95c724825e44a838eed05ca48a41748e62a3af4bac6e7901f23ae5f540ca84e52eea576a8ebd72110b636d40858fc101760b648a488e31bf20844739884f0f6e198c6fe92412f22541c776830f2ee9398e11e9182af23208c44e95b50db25704b249790abef189c30b8fa8aef702ec16c8d9b2f524f34af155d181760b646cd8e7310b622743db86631d720a04bd493cd2d7e5744b118809101623746da80852bbe5deca554db591c210ec9d455dbabb61f527e0cfc11b6a57dc16796c52876238a7e0cfc111c210ecabb88df106a0f3c30d87b70cc622742719125100e398c34095b51ede10448eb8e452b3d3f0646f8eb91b6a3f04085810d28ce488c8378ef89f8357dc1679721229250ec4714db586ca57da77cc3cf106a198c7dd4fef913a3fbaafbc8df0cc6372644e8e84a6c7185c9b14dcd9b9a372290ec647243945b677088dca6ef10ec85e50118efa4042856d0ad11c146ee53a91bb26ed5696b5694492b494a3e21d8db711be4a3c46e55b3a41256cc57350e9a00e56a4a24d44918495bd603381fb2de9392646e8e492e0e238a724ce4921d245b4afb93d306b203b49f781f51df20abc0ef82c9225e519c6da8fcb052e3f0421e8783053a0a641de942508da12847678ebd22d60c7418a94e9024a049c04c947d1f023e6a724cef921d257dc9e98e509f373abc1af8f9aa2db4fbc0fa90e92c420abc0ef860522da1ebc15e82c928ce3f2c14b8783077a392489793d31d6610f48de942507f63b341de8ecb1f16429c7cf90af1d5a4dac85d84d92032207c40a869f1cd640ca766d46311bd45b69f7860521d23be40ef8f97077a45b49e9948d1d9e3f2280cc4d92032200c766881926bd3926a468ecf1f913be6b1081df1286209418788dd1df2020c042807f01023e5c72490e903ea50ac9e9930d2b9653949a792bf1d9e100492388dd0c0a0ef485394871dbe131c8c593d91d6213948298ef52065491e46f83210342491cac4970505c60b9c8c355cb9df2020c72490e9261a02049e9942b11ba01fc1de81df1f2e0214bf4830f061a250c1578359012e572c8a29499031e3f24237904d1d9e128418e812529d25d2c77291809c933be446e81df061e0c34412894301da392484694df02de41f40ef8f971286464432a9518a0fb519c09a95eca9bf03b40ef8ef91f2e0204bf48943228a4f4c8c886552a31423646e8ef911c653940768085128642348c882e705c2537c83e508d83be250c412830d061e237477c88e329ca3924bf480ed010a0204a3393d3012e4514a4c82e52119392647194e501da3e5c31381a102ea05ac46f90a71c9205d40d180ed077a020c157812d025e04c4a7495ed1e0e519c0e3919104ce19546ef869f0d060a52724d07d2322519caf684e5079e3f5a83ec2e705c204a277cc2af03be3be47e5927511c53be60ef8ef90ef21dc483e96ca9df3237441282af03be03b477c83bd24ea238c87481f506b257dc9e982971f820a647e48ecf28c6237c7e18599061e0c3441289431c924134ab881249df303b4b1093ef11c63be4aa194acac43239c1b496209df3250c97688df11ba0abc0ef9289051a3be43c1894327e64f541e788350d064ce4872970b0d0620d4412894303be39bc8c888e30caa4f447d18e430dba1b6c43c887320b23b52b85d3d3291a3b3c85b88dd087a546cb854ed59d9a23ca6dac0c91b5949b60829432a9bf52648465377abfe4ddc8f04db391be02fc9ca8db329c1569e46e88232fcd473628591ccac1b23949119068a4134824b0695a729be47929ebd3d7032649b2bc7d0bf10fe431aaa8c8a906ce2012aeeceb1248257728c0c29923013d863279560ae0b5c1446f50c1ac7654d4a2f94ffa09657ea915c29f245556765728f32ae0b09bc1359704a37b0a7c3c1934ea2af1e1c3b7876c9c1b383482c91569ecb2b9477d4e0f8836494a856c5fd215946e6927904cab5707e41b296071cb93ca646e88231e51504e3d495bf11c95b463c796d0a13342fca69574bae964262af5c36701e63972a3bc60526993ca61da8f28a87b17148be55fb969657eaa99c80f0ab654cab4cc3bd0eee1a82a8ec8e108a6368283bcb532d8157f6b039538ab0b114cac24f339e665834ad394df2ca95526aa488e2a2f72b948f055498ca62234aa492b69d47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185ca964f5d904a5482931d263244542d622a90b4a6934d2424857119c06382cb8856919fe63ac270dc43b2b2d5eaebd5864527b9565eacb8dbb0c2e2394167877d1c360d941069691249e4d6c8349521250220941b282cf2bf23d748a48e732a825eb4329948f2d3e599aacbc43b1b762394471856b0c2e493c83481e703ca56aa6ddc43b1b76565c47396c50796436446e55979b76565ca6a88dcab2f36ecacb86170ad6239492782c511ba15ac3be8e1b080e17e4bac90c508f64142acbcdbb2b2e36ec472956f29aa2372acbc8e72d8a0f2c46e90d98aee36ec3be84072eb211ec86c94e31d5943163be83bd218a565c980864d2a325a3a6ddc43b1b753b7647387a91db936ee1e2895b1b76239c2bb86170bf2237486e86171b76239c2bb88dd11ca256c9278f3d11ca5f84471829f03ea3c2403c807d2f713c262fc861711ca36ec47385770796237478497e111c607d497481e503ce5cba79ecf3d2c9615dc98383bd078a1a1c6e04f3da05220dc7ac50dd90fe208c26690dd2f595f866dd88e70bf215dc30b895b2fc23cf48cd88b9078a237476b887f0f52208c266914f21c623741de8e071fe615742ad8e55208e1dec82c5047a08e41e2871d5071d62438c9bec64f0fbd5f866dd88e7078a2374a3086170aee0ef44ad97e118ba445c47188e50bf2185c6dd88e70aee0f2c46e8f09214e30741e78afb26fa2b947a08a61241252f48f98c0b275e29d48f0911923ea47fc83d8c9b1a3a351483697410a0a58b42f088e7113a5e2ab16cb752c26552c80392052c5a237428293af15ca29840fa8f2f161a4ca428b91cb2d7a5e24af2562d98263094b048c6518fe324c3d4946f1db25294a288edd29a15d062fc95a6afc34c1cb2597e10f525d0435f8dc0a8c3208ca304edd9fc2553a7f5d38921423ab2784d6930a0a3c22853c2af214d5f4644e97d0a14f077c7e54dbb887636ec1e290a72c963fac7b78eb10c9e185c1e58edd0eee1a0c97f88dc9dbb3b74343977d1046237276ed64b1d6219747b78efd0bf23e6c76e964b0ad61ea43d5925307f656c420b872d2c5a492c38985bb21fa5c9446e877b1d1e5d6276ecedd2ba936ee1e290a72c9649047f58f6f1d6219746dd864f0c2e238c4ad85f911ca3e6c2b581f906920b14a74947d0daa5a3c17495190f06460a76ed0d1104a4a727f5c61711c6429c1e583c52c9649044ad85f911ca3e6c2b581f907a24c1c97c90510996580475388a9083e105c81b925329964154bc782d705b23fac0fc8f3d02e6043476e8f7d24464d54baa96be9fd7450446e88232dba191c935551b853e4a840ef96ca9c7315ac71c4e81877a3702a3ec95b079620c441586bf28fa5f1c7768e810c825e0ca8d8feb1d5a1e0420b97689c7316e471c97c2a14f238c85387af1fe9429e1e290a711c607e446e90b9104613343c18dfd10fe4a126fed0d111c637f495387d52aba19546e550b991c642e443f901aa6d70fec6d550a791ca238c07994329d9b4aa4aaa92a69f3745b4ad3552da54e4344a96978ea17317e446e83bd104613347b08dfd1c3a42e4acb52d38eee4b4aa3ec6bf2f8e5df2ad4ce032b5153a6bbd88e49d7b1f043e3977c9df31a1c8108df2abb7229c97c55079c125572bbdc43b249e54426fece031c0e4a9a8ebc77711ba36acbc186472db5443e57291e0a5b34b6488750dda4be43729e4cf9f10fe53aaba2c57711865d126d4d1d92ca5443e86e8eb0a4b7582471953db8bf222e443d93da9c831dec36d86a09eab238c3788f54af27430c85f9792a72359dc9c85399abfe50faa59cc1329653c569d791e09c3357fcb1d4e1d9c3a38648b057739012464cbb954b3a93643a28aad4912d9959d67269674ad73133443f88232d724b9c70496609bc34a5c6f056d9a072425aad3c8dd099a569ab0bc2110eda230c10688e69c37386c70c96169bf3208cb4c57918996532abc5c8e70f525e2a717ce031c0e56a67059464ad271ddc7cf9692a6b31a0490e53978e064e5aafed5fd11cd46ee1068294a19343248a4886e9e7f2be446f8a7514c24ebc79f91baaeab1974baa926126b14e469c895a8a8f3412ca9a571986c20d6c478515f91ba208c8af933b2e323ac270fc6631c3d4e8e02d93a29eab3d5447152a38bf24a8ab9fd035166e4c6a6fbc8e503be4efab0bc5f92c2d46b61a491ac9bf737ec6fb92532e7d36d63e687d10d4d5476461951ca8d3403c3c19468a45748ac4714f039e0623729a0c4ff26813c0e2fb8f029f832094b9155d188aa0a3a736d5ed2445425e8f19096a72f1ddc9cb4e73ae4208447398e6d10b657447e086df1d720f147ba8db528ce51e26dacdb511b93f06ae8972110b63f0475c8e2f2f2237e447094672db2189c80957919f825c8442d8e2f1ce639b44279241113a1edc331979109b61ffcb9987df09922372bc8cf6f11ba208cbbe5479a38251e2b6cd7211ce6198c75c885b1cda21847e08e2f1bf23a5cb6c88e128ce104441888dd10465e44afb901f249652642e085c72c9a5df2b6cd5b511c2519c208889d249617042e380f9203e2374a4c94ab10465934b6c9154af230ce476e81e7279937e62088e091c0e10ecad04e2f817e36d446e55d1aba2256c71795d11f8202ec16c97211ce639b46fc86630da25f1cbbe4df98db61b743578d972e42452447182111ce6) (ReplayFast.packedGroup 6 0x4a84bcd576991ba3d04bb488e32c1e016c14f81f5200a5b1c45f88b92ef62374bb488e30bee07d4b0788e5200a0a7c02d8823099a431406283bd22b95dee21d85f71046133443f86171ff65dec20b959f10fe592c3d48f010fb55b1e266887f27525b1c2258ee12ef6561cb8a52199816307488b9218aed33d04a4988dca00b3d0446e94e32c96185c8028ed723125da44728f4111ba524c471906d18e231742fb951d2c1e07d49a38c1d2c9615dc30b93072b5e2dd4605911f169629d4a2d91df23e23d148ff907b24060a7c8028d451936347444e932515ca3ccca5e90352c26552c8038c7d192651bc76c94a528a24cb43d493b12c2a09ac6099331287e57fcb2a8afb09fe20d4b2d915eaed321fc3d484cd10465d64a6597ad26ce22e440483c50896105cbb4500591ca3d0446e85f70aee185cb07843b27524504461885b200a39cc93584172d1a489aa49d4e329264624bda4f4191ce083447288e71e820b3c1b29054aa1b1dc4a864f419e822374b018f4111ce0da447282c51f59580ea6a901b11c53d0660588dd1a8e239c5ba8c711696447c5728f4123be47c47a2960311c6317483691511a3a427cb0188e32c1e239c47281f9058a40dcb1f8f570c2e15ac472960311c6239c81b88a925f2454479087930d06386c7ba509fa4de326cb348a752c263ccca5e9034a4df208c266856b0c2e592c3c994c10d06456c70d8f7524de1b7c36e8f6f254e54cc443909ea2a32374b0788e711ca15ac30b93ad0bee4544283850508a6466cb0188e31c364eb40fc8df70ec2546c75c965cac072374472960f11ce185ca6a82c52c0608348c496170d0e1a048709113104a1e7473e561791ba239c472856b0c2e5354162820d2c9654e4940905521c222a441292f91cad39f66dd97832cb93d5e7ab8e7d21ba5c7c1289230ac07462430b856b0bee114c8a887712c061e4c34185051d5a585c32292ff0dbe1b64725962aa6bb304cb0a4f9187a20f3c7c8515b9176456a81bc8e703f240dab07d60f11c65f5c46e560fac1e4d7446e97b921b25bc475a843b11ca0c6c15e915526b640a4a8392a30d0e079c24d88e5077a3ad48aa8fc129220fec2fc9351108e2144b888f6f1d625e1cada96f90fea3bc2b78c43b2546126ca3050d9a6ba237486c935d11ba2394b0797d703ea10ec18d85770bf2185c7fd924f24d65bc47e086872d71436643f84cd2ef6185cb79577b904614142839366ad730ef42fc8647295643147b68ecf2d715ee69ae843b0bf23682795c4cd10fe17e44118e4f2f064d9aa55c7830d0252aa871d0632185557e9c4955eac1f36ec9ae85770bf2583c87197590f5221fc45f88b911ba538c1de9747099a208c7b086472996573496c93dd1f9e4a8c9b0926b1d5a1a4479550e3ac1e351487188e320da3174605935d0aee5ee464d8a6123d6477c2fc8b7511ca31c446e907f08764ebca83861715f634747fd977b183a436488b94bd23e63d148ff907b24062b9453a91e12232584caa5900718fa324ca378ed9294a51449969609184a304c7978b0d2652540428b85151d6249043d4887f26f9583e6dd935d0876583caf287a910fe2374a7183bd2e8e1334411864729964f6c7e792a326c249ac9b3869124cd57969ae843b11ca15dc2fc88dd1b42185c42d8ffb2ef656c4739926aac1f22fcb0750e388764ac446e535d91ca56fc9ae5257911a57249209256a6bb10ec68e8a6123d6477c53a90d9297a47cc9d797b919362dd46058f4526ba10ec30b856b0bf2450447288e7041a0b1446e92b121c6208c28288e321c2551c81b834911524be4af282e90f06398caa9535da6ba4ac488791192c264f84b1e535d9e3233b453091eb23be29d486c94bd23e6302c7a2843b1b76185c9ae88e50ad6493c68e8cfd275e17e457391e12232584c9f0907523d6477ca5e91f318163d1488c961327c2351c0ef93812dfa485c4715075ac7a101c3be8e2118164f8478c8ced1a3a33f46a388e518e23f8c7d38eb12d8a0c849c090752cd158f66a388e318ba5bf4b1e50e3a3d64364a5e92b118ba238cbdc88e51936477c5ba81df21c64ac447188e511ce39f4ab950e3a0da347460591f31e8a351c63896692c26406c81a5075adfa316abdcd7b911ce15dc2fc861720e95ee646e84492b2e4974a57553389b654cab7ed01b287d58f6a59907b2c7952be2248fb90eee5edc1fd94af2db5475e7dc882307f6475aa7ad3292a0253d2a83c43b1c0e541a7bccc711ef1455e8ab922f11e53de67bc944918f938ce6389207240631f48368c5b296551268fc94491c655eae3be97ab1c415766aec96fca8174afc8e0940aaabf3dbcaaf8eb09e131e74b2e5051983a59dc82857e18da220143fd8e592f293a2e30b965caed35da47458494a9271bfca495531a65a54c279ecb610b8a2d7abbbc24121b94ec6471829f00b64ec4bbb50dd9e5a01e48da578185be0b74bc0554f91ce1ea4aa7577791c6016cbbb9746a0a3445c80350c5ab0e5c8ab4ed69d11cd5d66473889d2f1558f66768c7120da58f285ad70d249e42d447150d995ca4822b62d04d2aaa40a43d790d0a9eb53d4998569f9816594c8818e32a91f49749e451cfad42474a82bc8e318ba41b4ab1515b8eea456aa68cd4711c65344a2892d5294a415c8e752dfa8de351c96f554191865b1aa96d64b0ad6)) (q (ReplayFast.packedGroup 6 0x3adc1089777276152163cb86d2a1b73dd491686d4af035e04897524fad8e493c86d94850ad6386cb28935aa90b239c44f9484a1b7493cb6388e321b6077c30b97592d8e238c86d922129065bbc85557599b765d64b1090b4a1b7238c927856b2d8e229cbac8e1b0f2e436c9d0964b1bce115487794d6a49f15acb639651249e5b1c30b879724e65b1c3cb81f5114e15ac6f386172c964a8c18d8dd725d21154b9c91b8a4e736ec939524f91c651c470d935ba7424c44a6450b5853e0804a6b829508aa3baa910c61703be0c6c2b596c72442185c2b582cf216a4d6a910c8e7113e21fc910924f209a5ce43d793f722b1488647384550896113c9fb92212ed959863d7904ca5471d84b6394831c36436aa6cc4530c2e4a0a94fc7771ced49be7f98dc0ac431e3c86d5793af261f6a86dc4531dd13a4674890db08265bea9ffd3ff2fbd487e1e2849b243d41de5a5911f20ed46b6473820123595b1e47296c72c4249bc46e929f00fe0af416788e705a20b4c3d797470ca6238ca6c82bd059e239c3d7887f099a532c2bb87e71ee5536679681f527625c7c11f912324454a7eb1088e524de2374b63861708760af426685f7059e239c2bb887f0f5e5d1c41192b10c9e191c471929f295207d48c494d908760fec951849b2cc15366935936729b24b64aef92bf0f060a4a94fc57711863ee41fd929ea4df49bcb0788e329262372b07d26f2c421ebc47296c711ba583c6dd946111ba5c5c9375461a8c201fcba3864723125a1aa30d137099a21fc21d94612e8e541c41194cb27b60ef48fe95a91ede2024405869121463dd2b07d62111ca583caac96c72fd20b1c78f93d6aab32394b63960f2f9a588416482c72fd2237493785770f5e02fc44e955924de2374a71962111ca0b142fb87af11864fd4386870b1fca49aca265559a26e5c7c79681f5053e1a1c17f92230f3a0ac4bdf80530c2e524cb15900f0db25564924823f295e597c1e881731ef5583e472962105920b1c4a196c72fd2237493785770f5e02fc6dd960f1c925edc0fa9189261a46f43c18ecf07f6413ca469223051a4a743ce8fbb0cba198c85d8ead24d64c0a986cfe903ce488c98696f4af6f2374937962111ca0b146dd96c72c1e39243c984490d065edc7068f74ac1f36ecb6397e911ba49bc2bb88e5113a538cb07913703ea0ef4b25843b0c2e46249838f21295e46f43c183fb257e3faaa57cfe9266a52bab07d26f11ba588447282c50f5e230cb0793f4a26f44dc853526f91ca5b1cb1088e7058a386c16b82d90f5e237493797b1041a519c88794d511c64dd492896011e59443e53091eb23be2394b6388e72c420b6416288dd24de29d4ace94bd23e610ec30b93af2f620b5ca33820d1936351c3d78c711816208ca6a88e318ba3474836910f223247d4b348e9b281654b2b00c6870f3a592cb0054af8d0e3dd2937d62111ca239c16288dd0f5e5b1c41194d511c649bc47388dd2c42239416296c71c364974a5794d527de238a937d26f0d061e4c08297bf2a5b239c0fc952d069a4202b00cf752f7e5804bc8810d111a5e6c47156019ede5e44b00978f11523952bc8d2412f223dbab8bc8c30bee5c5c283948eac432374b10967b10461ea4bb5880b1012495443f95cd08760ef446e882327b621fc2bb84cd0bee4b6436f93c8ad0f538ca478ead1e5a1e74a6486172d0d4f2685196b4acf72374b63962129aa59ec47155a7877a3efc350516f904a45babd8d1372f795886b1088e32f62524c46e57b1ad8e55f44724e31861a0c5c8b75621ac425b1cbf48e312f62237492e84cd0bf22394b6395a71c9e17842ea93c92eb23cb470d8e731e115ec6b63957d11c938c6b1096c727de23927acc4490f263d62b10c43b2c4238c40fa96c70bf25fa481088dd10460ef42368df307f6191c6d5562191c64ac446e4e3183ea38c4b6388e524da588472481a10bf25fa405f86872f6223749a695a7099a208c1de85e127b6453c720978b1122225c84193931b765254149878329564dac2364e31887615acb6397e920ba38c4af08e310ad6417447296c72fd202fc8df91d711b946fe8538fe9051a1e0c3ce93cd257e46fc9658f58a37f185c2b588e7237e565c4548f40abc3238c7f195e11f6a238cb6388e52cda55f27dac28d0f3a5ad4328951921c138c67188fb511ca5b1cabe887f1ea653ac3868daa9f6b23940f281e70d0e5b1cbf48fb511ba208cbb44e3191c64ac446e54958f3a52547ea8f749c1b3b5c46185771d9650a436d86dd2d2612743dc8e0caf9b0c3c1a982a52f9940e6412939eac1f230cb07576991ca0ef485381f5113a17dc2bb96c72ed215dc98385d520715da684b91c12042185cb258f211bae36ec7ba560f889215dc386870b0c2e4a7aa86c8252a193d06b15865d1f7544f60d5913cad8f10ecb6388e303ea3d043d488dd2c1e4ec413891bb2ed2208c266887f23123b5c4728e312d8e238cbb4960f11ba3d040fa87a9053e016c47295871bc2550446194112f6249dc162947e9c63532cae68809101638c42bb88c31d96504434191569c6338c480288e29c63538cb4e95a11c624d9a8ddc65d0db23bf26f0c8e3053e07d485b91cb2772488c0df9702a867238c14f81f5058a0d24a198de1020e46ecb8f9231037e08eca0e56c791ba208c32996f6a00b42dc7fa82d705b2) (ReplayFast.packedGroup 6 0x20d48014db99f9e424a99bd337263e33b46edccf124363c64688536d91c203240419012afa7189c7e656f78ca6208cb7b54d199365342bd7c7930d065ebaa8fd0a911865a4c2c5951e9eb320d47ac576f904a4e6a880d3af220157466768e90a2b733ccbb58f1925aa456aa7cd4531e2733c4bb58f1329f257429b8d21926ba3194b8e4e8da7622372a85c7a9106a188444e95e2a9f33c6468a56379a3a23949098cf12bd65dac67e8f131e3258da72ec0c727a6519cb7a5719ae323972789cf192845484e678976b1e32508c909533799e65dac99b9107263e3c4ca7c8ee32a16479ab51c7bf2d45513e24c95809fef3fdc8398f72af430f3c21e87932f413fbea4c8fc29ee3198c7b888351fdd5e86bd0944ea083238c1019040a763237c2718835079e18847eb4f11a42a3c42b8ed06d204956ce8f595b2a96f51bc76c92d52c3a484e87f8d1524263b8aa0dd41b1d5d43263d490c8aa27239c44f9512ac0b4d74b02549d98b648628bfc8e300ae09bc8bf50c9910615c444e90c8af9b3074605954b26ba3942a0dc1c5283556b60c895ac9ca3304c7198f791d214efe63c91f71e3a4834898538b96162c346df933101ca4e2abb1d1c12f7d5e4ea37956b240a514c9058cf1242a340468b9792aca3594446e567d8f3a1e4c79656519c9e2384b28967d28c65352b3ece4f11c22394b3e976305ae0b648598193236d5d8e72788e111ca02fcb3e94310c4e5d8c9df8571249a594447192ad1ca2077441297cd2f5a13343d48ebb293a19541a694b71b7a5c72be6c8e5017e39440ce81a711c607e471883492f9a4bec9d88e8d26e23b94bb782ad05ce461402997d32986462c9b68ddb019e03346dc91709d1b238c0fc88e5017e38c41a497cd1d194efe72788e111ca02fcb3e965106424efc72788e111ca02fcb28967d11c6077491082d9296d4efe9df92af05ae52da910c1f9257559f672780f911c1594672788e111ca02fcb2894d5058a59f4a1881a7033a4884341968f2d660c3c1069774a443393c47088e5017e59f4a1886272ca253541629763244215c48a49307249a4c5c3c987712601488672788e111ca5944abe94d4a6035efc98056b380fe0834b59567d9c9e03e447054fdaf7e53f4b3e56519c9e2394bb188e1017e238c0fc965126ea1a0c3c997bf244250c4313935b113a15c4be88f212c554d6e72788e111ca48849ad4f21906e5b12910ce4f01f22382b28c8e31c9e2394bb188e1017e1a1cb2894310c4e488444e8571260e493479094830f265efcb3e8f7510560f2cbac8e4f11c2239405f94310c4e3ddc76597630ae222740ce81a711c607e416283492f9a4bec71897751dca4dc47468ec5201e19549788ecf0b5e4dec27091c8a907393c47088e5017e50c431397630ae249340ce81a703f24b0c03f92e3055246dc0cb93b12eb1488672788e111ca59449ad575990465eb29d8c8e5058a5dd29add35b05ae0b6485993b0a6b7238c0fc8e4f25762382b28ce4f01f22382893d56b1a2a441c9029453241633c496a8d01224d3b0e3088ec2a763393c9da5433848a46128d6cae524114d262089348aeef184431288f2aec723840829502a6233fcc2d55781aad63c64bc052e1acee304c7198c25241658249088f7925c147e688b91f8a4e3386ca299270ac831b2cb2094fa9e57488c14b538b84ee09e44785781a4225e02938d61d24e1409690291f71d215e4e70d9792a52f2b94799537fa406401c90592ef242251bc9bf52dfa4064bbc90592deaf03386c938cd152f275e4c7715169a42a456aae8d0ff2ba14b8670d946f25c23b8abc9d10726894b869709344aea3307488b91fe9d23482ca379131a42255ac8add0ff1a2a57467719213a20e479a824cc8f20914b5696a9212aed74b546835423a846484aaa3d4231a0d47c663f8c94a40f31f490351dfa3be47c28f9d1df23e53cd679a91f2a1ff351487f51e99a8a47a28f3cd4523cd386e6a390fea43b351c8f453459a8e479a8a1cecf22853ca646188e6a76f4edc47357a9af52239289ec36d2279466e8cd88e0a387470c4704f159e663c529d1d3a311c5404680888e29beb37d479451d1a3c247429a0d34111bd54ce2649532adeb03c4b7a539ba73623926dec0fd1b794e769ce91e1a4124782ba2c6170876487a727ce4f11c94df6920937d1d61493e83d9204a6bb302c9ae4e4fad8e393c9279745058a239c2bb9470ae8b493ca6a88dca49f5b1c92781df2e8a393c16b82d911c60804a8d924eae8b239caa7974504224d12927c8e3053e393c92796c7243a386c16282c70592551caa792a12e8a08441474e1ba43a237472796c71c36462441184cd0cce1ebcaf8976b0cce208c26688e3053e1ebc16b82d904025744b81915b22623a44ba89792aed7239c76e976b0fc245a2748c797101e3a44938521d91c6393c0f3921d225e080cbc0521d9c9e493cb638e1b11ba208c3cb84cd0d0e17dc3d78f75243a238c16c929720494876473954f2e8e4874384938a9c37386c47388dd20563caaae8c4532ba1466e45f861d233557c63cb8fba9c9f5b1c72795f1262236aa727c8dd0bee133472788232d8e5d8c471924f2eee46b4b63974528655d8ebc18edcaeef238c46e85f7099a393cb63977711c60a7c46e84cd1046493cbb1820129a619549d1577791ce3b74aa787a92e8a))) (q (q (ReplayFast.packedGroup 6 0x4cce67e8f1926653bee5728b3714ea3beab12c7890e76418ca0b4dad9b5a23929b6cafb233d36b64708e8d1b5a4bac9b680812e5536b64708dad2c4a326c53a8b772ab633b483696e319fa3d2c63896e31e3233f453093af1e6e4d7446e96f718ba31946058c1323d62cdc9078ae524124c6cb09949b289241b48fb946f2ad6345498b91f527c25694902920b2422429457d919f2d423b4ca298cf11a02344468e931e9e973c6453093af1e6e4d7446e96f718ba31946058c1323d62cdc9078ae524124c6cb09949b289247dca37956b1a2a4c5c8fa93e12b4a481490592112a5e33c46808d111a3a4c7a8cfcb3715ca2d2c77d88dd233e4f8a6d6cdad11c25894bde808101065a926d6d3b111b95de6bde8ff50102020c858562591ba208c1de87772c4a3a34b7b90ed25d65e5c32a827f2ef23f22735ce6b11b953ce0ef843d0eee0d3446e8823077a3fd416b82d91cba519c7ed901d2dea3f0c767972b099253cc6d68f4b20bd58963bb8a6116ee4ebc53a8f3723d62cdc9078ae524124c6cb098c0b1826526c100834d11c2556c67688dd10460ef45a58efb2c4a23847f788df2dc60abc46e87a9113a238405f832103be10f43bb8823077a41346fb82d728ce3f6c7e896b724821a0c87895a6ac4b3074746935d2dee43b4af980bf28923174b128f4718ca5a8476991f111ba208c87686552dee31743c995f3222e10f46058a6123d62cdc98b920f15ca482498d91f52c264f849d78a751e6e304ca4d95a5069a41b4b7190f504d6481478e8cfd2a164cc4906956b1e322bec9088d1523da41246788d011a22347498f4fef9f3e2372a79d4f3024e3b7c7f74e6ba0be13247e1508b91c63ecc8454f9fa9de4de47cf87771cd5556e472956f2ab5588e46e97972396238480792eb2b3206fc21f96231d3a5e62aadc2c52ab6237441183bd216a39ccb7b88e3040248a4454912d0bfa185c2c0918924e6421cb67843b11521ea492e8ead1d6a416c20b95ed2b42488c9e69622aeef20244059777220944b646e90b52dee3174572912d15f6479459b9209167e2d2c5a98b7721824d74632955b11c202fc7dc8c9b058a238c91491eb241e4c6c9d790e91e9a4864100911718164c5c8fa93e1183a552cb568e7306964f0c83691f71f821e0ca7f928d26625aacb508ed328a6419c3c187a911c6091c12a94a12aa60ba47768f0ca0cf347499b4fc18f5222a4b7b88e304020b141a58823077a37cc3e4864f2122424c86a84e509b63f0483390bb294611bc12197849f732374b7b88e30402556c1a58823077a1ddc7dc868321da238473f96a30f9202fcb1282c5245222a4100834b2786090c84984e509b63f0482f9785af0a3f6a85ad55b216a2372b67d6cf2e325484b06829905d241027dcc8dd0bfa1124a128fb911861ddc1628823077a16046db8e732dee1a0cb6c90972fba3f64471926b1fe648a471588a90b5544b6472955b2ade237483f82c5069653bc976912c9fa71ddc341869ea25b188473990d5225a4f0c75684171fa5556e9d888dca117238c845955b28ad39ae84d96db1d5a39aca0050e994c229d47b24ded9bda43a289ec31f227957a6af488e0a6db23840d0936c9f83025c07a918a9ba729846e9512391ca0af446e88e306b25fa4b9480bf1d8a03dc101805522465c8c7188fc128d20c3c11f826904da091497a92d728d653128c3c8e303ea0d6402a9123049251a29cbc43d272d51a6a3491869ba74ebc79b5719ad9e0d6418d82bd22523f04a8890291c6258341878e7325023ad402a97191ba6384a762c6872595460e21d9182ac33126cb0c54bf841a0b1475b84e12f0a5664a5f51838c2e571ab12c8e30caa528ca508fc904fe5892736c70d2f913c3612d8f0d224639b2a8cc30f11c202fc47183592a32460c762826925ae45128c1c30f11c202fc47183592a3219547629183228a0a6496b5273817e45b4b7950ef9c6e5602b70c8dd0bfa0ef423696d9212e49ac26d90311c565b82b6cc8dd077a5b62736c4e51cd95f8642c88532fc1592e0ef8fcaac170dbc07681a1014a0554b055565887a55944794f37966e2b949048b3f11ba4e7479b90c0a16b5444a31916d11c2588630b96f2addf00f498554c3a986519a8e4c70926a13cf663892e125be3cf4a9a50c1aa6a4eec86052f1a77653d2860cb37218254d498ad31529e95dc647181f506b25dc49468eaea2231604888500f91c2472ca3392ea9d8b52640c78fc91dca528a6dbc8e51b6e5442b04d1172c1148864728321017e48827bbc8e32eb2016413781f528d31954a34575991c60d6402c826f03ea461aa7fc77d0f06384287ac8e303f201641379186a6ff238c62e906d26fd58ee59b963a9e672cdc7998b3f1e6e4e7486095351b7e43d2b1dd63b29fd520e4728321058a4aba9adc259049e431a6e9cedf1ba54c069f18f48a62f483c8f9577585324cf2b58c3bd209e5ac48a256b3a7a6488689c9028a9471954767871d230d370e2c28dc2a203298453a91009e7b41b44718f3d29464c8a8b8d3b111b95e0667e9780a38f3b9c8e354ffad8253fc7a64f71a1523dc49ff508f91be20d48475337a8de31c4ab19526af6b188441a87a9113a5704ae38411087e10e48428fd29f0b237c41a8f852f69549e679976b1c663b64a938f1925a9549ea9393369b73138c6dc500391be) (ReplayFast.packedGroup 6 0x405cbd5877d106a3f8cad14ed1a37639ec3d78ed0ab4717e421d95072b465e5473b4df79bee2384abe88e4a36346c439c8731231d37de5bb88e11b5a2374a3b97eb2dee237c47182011bee539c040808311ca0da4a4f4df7af7a2374b7b88e318ba307488b8c0b14c247ac5729209297a47cc7a291ff20f629d46d68f152232584c90c96db2fd63b843028ced287e4d7463291f7241a34746fb978128de43cc64d8797114e107433387770d0610f4be494050e0a5a44b2196410f5e57dc14593cc9bef2394b7b88e30402548a879cc7120da43ca6cfcdad28ee40fabded7bd1b3e36b421e92b111b95ef66cf8dad11ca5ef495888dcaf7b10fcbde562fa3ee51ba6cfcd9f28ee36b26cfcd9f11ca237c190962f03be238c1008dad2eae37dcafa80bf29064ab4aaa87af05ae3a5ca3390d12a0e4b4c95f9464abeb237cbab832103be2384afa85f92a0e15dc6db916d25e648bc8cd95550f5e0cd49ed8e2f21a25eb485d83b9257e5d843bd865521c5367e47288e32ae658bc10088df0642077c6d697571bee367c05f92ad2aaa1ebc16b8e9728ce541c96992bf2482430c3238db09b3f237c472962f2eae238cab982010642077c6d688e10bf2541c7cd9555209a1ebcbc74db191ba36ac1fd8db0af1f59941b492bf2f1e4a9ababc43f08764baaa17d7ad285e20dcaaa562f9b5a51dc6d6962f11ca238c46f80bf2cca0abca889756a07f0abc46f81df207e4ab2a3bd47711b93bc63d79253235e22a477857579bee0c840ef82012c5e02fc95795552d8a1ebc16b903f28ce10f4bab8d9f2bee4aa475892a72482132cbc787d91152191cb15858f2b7257baae1c43b1b76570a7f3c3fb1fcd5faebf588dcaf4f5e9c866527d9da649f28fbd06d23ed5b6e8369204a64317149905605ac0a3c6467e956b1a2a4814a29920b25aa5b6a78ed2ef1e3a39aaadec80f2b7959be8c186170876138c8548e85106a3bc484986632cde578cbef944b0dbe1ae475e8dfaa293238c8a49010ad37185427188352d355cde2a584c909fe5cda877c49921dd5b6e98f8cf126654af63c792bcadd323742fe877710460ef4b7496daa07f0b5c16c94672c9536b66d688e5207e0b3cafc503f91ba5bdc78c8cfd11ba40fc68e88e51b5a302c8f58b37262e483c5729209263647d459f88e318ba0d34ab992b9202a33b43d788a91f862bec8f293c5183a445c8ff907b284a326c840843b207e36b447192b90f5e405445488dd0bfa5a443c0877b2eed4206638908120da2d2c96f8b5324325b0498a963a9f5f23744118df31f5e191c7095315a7764c52bbbc7970cce23742fe8823077a460c9b18ee92eee59cc84986bf24dd509646e85fd10460ef43bb8449284a1a0c8f197dd1cee3f6492084c91fe639548be53c59b5a40fc47192b9202a22a43d788dd11ca10ec2fe96652d23237441183bd23c65adc6f992410c9e5a448494fc3a02a22a446e85fd10460ef427f8fc3278a130c74688350a6653ec33197df21023bc2978d02325e2591a81fc8dd207e5bdc4715271a8de481476c921124e140fe6058a6123d62cdc98b920f15ca482498d91f516ee584c9f088e11a3a23946d688dd207e30748b891172dee552c05f96ad18ba401cab99657257240546768cfd0f5e0b5c16c88a914ea3c64a338e97275e374c8098fdb273a4d743138c651e7a237441183bd0eee1a0c21e8793212e578c8828ff313121ffa79ecc9b1e7a42949b68cfd222e401cb508ed323e241b4bc9503f9b5a406c4728dad25720b6447082d728ce077c81f88e51b5a4ae416c88e105ae519c46e8efb293246dc9d84efb91ba208c5bb8a61275e23945a58efb166e2b949048b3f16a6302ca2f8c1323d6483c98d961329365a7c6d692b905b2238416b9467202a22a43d7957319da077cb2b8d1d2aae29d446f8afb064202fcaf491b7233e45acafb819522064fe421e8c0b23d62cdc98b920f15ca482498d91f52c264f84ad28dad202a595c100834d11ba208c83682af2d96481414c96d51b7e378c880935b083a5b440f7510198e23de49069781297257cc8804e6ba41a5e02b4fd69f2be63d1aaabc77711ba10f48f196b72482208c1de95571cd536b646e8dad2dee238a6d6c8dd1b5a17f4aad88e51cd25a1421d8fc92b2623748c48e731d1a10ec2fe8da11fea0b6416b8201069a208c1de9467017e5bd4b95922326aa3efc80e846f1be6193ca5192612175368621d85fd24ba185c6d08ead10b6105c9a884692b3d564e3d488dd10460ef48f1846f2d6e37cc920864f217613247f9959325313f264728dad1cd25a1410088dd0bfa556c41183bd2cca3f2493288dd20fe53ccbbc5265a4ca237cb69832103be08041a697791dde02fc0d0829d2e0a528c8765265887623742fe966523c6077c15792650f52208c7de8da10992212c94c4e6991ca36b4aad8e691b5a2394100955b1dea0b3ca1c4ef58c2e160446e85fd10460ef444e90871f7939a673482cf287139a646e91890c2e160484e925d1ce63ab420b8ed70f52185c21d95a12b3e3d8473495d49f7b227492e87a903be185c21d85810bfa208c1de82af2cca49947e491e32d6e127c24e90bb1d9e3ef49208f611dea559c77e87ff1096213c43b94170dda51349418f1711be141cbd8816d28421e54a01965cadc31ddc34196e09b5b23746d696f711c5)) (q (ReplayFast.packedGroup 6 0x2d4cb608b77287e304c6f692ef23be3d149f0949b2b4a0ef43028d1d11ca5eacb2b885911c233b4ba394772fd61a4432788df22da417c8348c9b1b3e51bcb024e2991ba38a4b08849b1d7636b4beb88e303f20ef430288e1271a1e0c969843f2ec24ec29c6ce052f56595c472885311c236b495f905f1b3e39ccbdf90d50912121c270938cac235eac6d688dd077a2394b2b885d11c24ec405f968b1b8138a66d688dd2fae238c8368c711816317488f8a6123d62b9490494bd206a2d2c53a93af23c22d4cb608b77287e304c6f692ef23be3d149f0949b2b4a5b6c1de86051a3a2394bd5965710b2217442588e119da5d1ca3b8823099a48343278afb22c24b6471495012d325aac64d8d9f2ca65a84a37952f23a633c487d96112ed6508c678921b1bb63b6a969d2d32ec55d8610683492b025d8476781bf29864f02a27c401289d496692c8eb10c9e3a1ab2bd65711ba23944708dad28ee5fac46f94e729ca020c04088e321625a22b2bc8e52a72239446e8dad28ee595c21e94290eee1814a6a841d0f1e0ef47f397ab2fd645b446f88e1114e5014b2195f708fe1da4041808105165a94aca90b12011595e47288dd2cae36b468e8ae514c251dc6768b77181647ac90494bd23e63d1481a961327c2238464d8a752fae3c5462e943f20f652ccb6d920b0402326ca91903f2f024d74632962ea9ab239446e96572f5636b468e947715f633b45bb91eb15ca4824a5e90352c2631c40fc906d2a46535478c8c5d25be1ddc6058a6123d64824a5e91f31e8a40d4b0993e129aa317483d920310462d2c1de860514ea10f478a91e3287e304ca598f1d18f21da46328e7f1b56563a96fcb77181647ac5729209297a47cc7a293e120f623940fc952319fa41b44708c9b25be40fc90c4dabae025aaab2bd6f711c55a9604180812d495ef67e79580af5736b4a3b97ab2f7a595c6d688df2d8e2394739857710fe36ac38493faa9c75104a71926b1d5a4e24a6d559ba6b236aa8e6d359215247347f0959b2fbd438e33385f92a0e1e5c7c195f11eea20dc34390e32d8a3ac2b2bcdad28ee595a7aac8e30efa3d526e1c3cf0ae2227c815879726b24b246e1938921aa487c7c9565791c25eac6d696572e662394717926d22915cceb2b88e11b5a2394b99926d1b5a237c47088e52cae4e94975843f2f565ccc041808110fe1ea4ba64e0791ba381c70193ab10463fca7c1c6d91ede42ec7c150db8cce1e5c0d090db2b6a027cacc574d840242c4a4c834d023a237492183bd1ec21334ba69798ae67238cbeb88dcacaf5eac6d696292f7a5eac46f88e111ca595c20e87971b5a40ac44f80bf0ae24d64b9986672d163dbcb98938921225914270880d0b2216547c690bb270e5602b14c571113a58a49834e839ede5efc36995b51d620f2cbe38ead1d065df29c3c43f2bed5cc6bdf86d324820f2cb98573391c210743cb80bf06365f04b998e771c02382496493872bee5bb421f83d12f1939de3cb8f6f1cee5df44aa864f25ce42ec1e28493219310fca535657981636b45bb88df14c247ac57d91ad11c2239453a93af22f650fc60997bd183a52f481a96132a964d74a2480bf1a3a445c8f98f4523fe5ab4bd58571169631c47198f79041a595c67e90c9058a38c497d968b1eee1a1c341968f2052326c46e8ae5063e51bc1de97d71db2238c62e952f069241b4b0e8f1121f6474cb5096ab29ea53fca8c4f77af7a36b447097ab2cae2d2c88b8c1d16ee302c53091eb15f646b4a5e91f31e8a47fc81a96132a965ab453a93af22f650fc9ae8c1328923de48648d1d11ba2b94638935d2fae31746328c7911c641b41de86051816304c60e954b1ef215c443f84cd10463ddc89396ab2d42474c824933719361ddc73f905ea24f1814a8094f51c124b62864ccfd18e23474676914921923c648368c5d18ca43cc63c912719361ddc21e88dd0c0a564ab2bc8e5059e36b4bd59439229137deb2488dd2fae238a76dcd17263d5a2e24c8401249a189cafb968b22894526471840722915eae47295392f5546c66d688e30efa101c2b588a723623b6abd5d7ab2f7a4294bd58dad2a9237dc2fc86672cae59c434286812a76405495c87af2582132c4078e0f2fc6532caa888871116166c4159626a5835eac6d6954925721ebcbde8df711be59c44c686872cae36ec2fc8f9b2a0e4b04871ce05223610ec95f860f0c3a1e04349877b0d22438a960c6671d624b048dd96c50e5e5e8a960d2411d624b04b6256719b5a237c6fb97bd2f56595c6dd86670bf2552495c96710f5e541c94284cb101e532cbf18805110e222c2cd882b2c4d4a163338f6f2909589e21d96269e3b33b478e4e0f914e3b6c70795bcacaf595caa457abaf5654e447257aba3d636b46fb96c72b6652f48f997bd041a31c488b8c1d181633b4472952319fa3c6468e97ab11c63174942958523ea1a0c8ff8c9b20f64dfcaa58f3f2ad95616bd597bd1bee36b410688e52a46347478c8cfd19da5b1c46f88350c360f3c62e88e323d656cca5e91f318e2445c60e8c0b1e7e44648fa91ff20f655b4aa5937f19361ddcac287931fba38d493c5285a50a40d2ab6d56d20ed5eae6d68df72d8e237c1068835202e17e4203877d2f561a049c493dd1c5a44d471086951fc6541c85d8ed124ad5eae6fb97bd1b5a17e420396c711be) (q (ReplayFast.packedGroup 6 0x1df4a979212a633326c6058b7714c247ac8d693af14ea45eca1f8c13183a52f481a90772a964d747bc946f222e2d2c88f91df1e8a47fcb568e3319da483463895b71a3a4d3c53a93af1696239c53088dd15ca5f5c41192552e024c64b5488e318ba54bcb50906d2ac5370eadb88e70ae221fc44f91592b6e239ca5386211b85529eadb88e70ae2239447088df017e529cafb83cb1f1a13847f05581ab6e4a9c47354f194ea302c5a58a6123d6447c8ef8f45222e30748ff9297297a45ec81a9077287e552cb5697cd99da33f478c97cca69f10049a788dca54f15c447287af10fe599495b843f11ca077c95f92a728ee237a953c8e511c202fc19095552d164a9a95bc2af03be429c1468211256d4b262008499259253c4ac05563aac6456a8cbc4010932465aadbd5b71b5a595c7818f5b2b6e36b4b2b85f92f56237cb638ff922ca199c9cf8dbb2bb62164429843b1caa23741de84c7234e45848b697a52f8e5f82aedd5db2aea3d6aaedcdad11be595c7fc939f1b765eacadb8f5b22ca2394b63856b2bb6175cabc8e7329c62372abcc8df1ff236b4adb8f5b2cae5b1cabc91b0a73f36b4adb8f5b2cae23749cf83672452238c21d92b0a73f5b1c2b586172bb54596472951103be0c848b688dd22ca131c9cf4ff99eb60b144724f5b9b5a3d6caa495b71ff236b47ad9549040256dc26597ab0f5e2394167880f2996522c45495bc9ff338bc95c4f5b9b5a595cadb820d1eb608346d696572d8e237cadb84cb2f561ebc47282cf101e1364a658ff921253d6e717856b2d8e237c7ad91af115216dc87b55b79b5a595cbd588e52b6e55bcab98e2128823dc4adb97ab11ca36b4b2b85f92ade55cc71096491ea93dc67b888df1b764e82710c43b2cad3d564718f55080e1df471055739b5a56dc472957311c63dac21d96569ed74ac446e569b89c620d42a4556fad8e54e445f885910a655bc46f856b0c2a5a6c106834b1ed55a6eb4d843b21ee138c41a83b9078e16ec2da90931c4a449474a919326c156de6d696570bf25eacadb8f69117e216442988b926b210ec72393ff1b5a2394adb90cd2a920804af553ffa7fe199c1fd97bd282d391ebd596572b6e3da442588591c8e10ec46f8dad2cae17e47cd90e32a0e1e5c7ae97c124b2126c1e297269c8f595cbd58f6910a621646d695b711ca10ec72395c51c8e552410081df087622e442c88bf109617e47cd83212d8a413419a95c32a0e5dfc3078eb10ef6418ca0686552f95571646f8e892a0e186cae24f69a19a36b4b2b88e52b6e55241008f692f1e4524871c6670bf242943cb8f8311be3e6c6dd94851f76438c34387af2799452621d9656aeff541cbbf578facae36b4adb97ab11ca10ec86695072a9208041b48f5b2cca522c3d792bf2f1e49044c297caad8b3e6c19096c4ab6f595c6d696c728ee237a866cdad2cae4334adb91492c3e237c6dd93a0a293452447282cf287156de86696571b5a15acbd596c711be1854adb84e3106a44d445f885910a622e49d98db9100616ec2da9772a26b44d46d696572d8e237cadb90cd0c2a38e48a482011a3a376488b8c1d18162d2c8f58dad223e477cb2b96c72b6652f481a91f523fe237c8548af92f56178427f8b7515ce584c8f2954b2d5a5b1c46f883509c63c6467e9117183a33b46058ef12cfe4f3c64d931d27324b82adbd14911ca0b3ca1c50cd8876595a8a4cdad11ca595c2fc88e32292552495b84070efa223432996c70436433446f861509c620d4adb843b2cad56de7108e391d624904adb865d212944d6b2b8dad11ca44d421d82011c8e58c46d697ab11ca391cb2b91350876077c2b585f92d8e599446f861509c638e480b884b118622fc42c885311724ecc6cf965922da50bc1dc8e2126c2164c7e794caa02f36b4b2b88e52f5644d472396c711be405c1579665040210ec0ef85f92a0e5adc75897b10ed21d94a8295b123455ec692096c711be138cbd882952cb245b428696c51de220dca168801115219a4a9e90c6ac63229c0ef856b0bf2185cb1888df1f3636ec1908eeb2d8a554c7144e47a15645b4bf5513591ca077c6d696570bf25eac47191492a924adc203877d111a194cb63821b0eca4334bd888df0876596427191351c4245b47238eb124825b1473d88372b6e4252714d6b72c55595e6d696571c525d34472956f1c5d5d36ba688e52ade38a27d5d3cd1f323eaaba6d7ab11ca38a46d6947711be4bac21f965710b24e948a4884b11c2020c040974c9c5336b471496292cad380646e94cb1046409a714c8e52f56595c42d88e11b5a56c47148e010d0e385c16288dd1e9e4e2434288df09824abc87096752071385e42d95b110b2217442588dd2fd61814ba38823099a45b470b86910c9e4b649b392bf1c9a10fcafb8f8c9c0336b47008df711c223947148dad2f56595c700885d10b62374beb88e304023f7cbe28f4f11be02fc3cb8e73058a56c4333968b1d055f1620e946311be1884be24e019b5a595c714841d2f56216442e884b11ba5fac3029747104613348b6864f25b2380473b4e299b5a5eacb2b885b2b62239442c88e111ba5f5c47181f91c521a1c6f682c525f63f7c1b19389276252fc05f90e1298e373cbba4ded9c521a1c6d688dd2fae238c8368c711816317488f8a6123d62b9490494bd206a2d2c53a93af23c2) (ReplayFast.packedGroup 6 0x227c41183bd03be0abcb3290a72e7637ccac5864f2b7a574c85d86272d6158269ae8c6523ee51bc76c960906b23b1467e94b724fa5a848cf900f058e588ab04cc1d1a3a238446f80bf15f6326c57288dd269e2ddcadb8a6119da58249098cfd24fa5a848cf91d127493b1615e97291d8a461ab04cc25181647ac59b93171e8a483c904931b2c264f84ad29609289233b478c902519da239c3d48f191816298462d8c5d2e3a1bc443e86532cd65c3c8d58c672b5e5c04980502598ca4094b8e9454ac9731c464d8b77181647ac9a78b37262e3d149078ae524124c6cb0993e111ba208c47095b714ea374c609949b2b4a38ccb25917126ba5bdc7bc952f11c607d447280bf2bd24cfc67683591a3a52dc67e82bd1e765244b8a97231d8a38c4a338055061e3ea4a3481a71dc94cfe64d8c0b269e2ddc53a8ae51ba6304c8f58b37241e482498d96132936592c9ae8f7928de2374b7b8c712a5e4c5c7a293e12b4a38cc76c95b71a3a484ab25cb7723d64d3c59b920f15ca482498d961314ea374c6058c1329364c5c7a293e12b4a38cc6388c9b11ba2384adb82af2dee238c62e906d29664bbc472964b1e324ec405f8d1d2b1633f4a3195d0abc72274af1933f104a4a7299fc7770d065f74ae395bd267d4936a378ed922d358748b455bb855e56eaa5bcf19296d4d3eadb9753269e56dc3d488e6a60f426c9c48571276616ec2da9307249a3dbc44e8f23079e5f44a7e83b9093646343cd84870aae5eca9a7d477269e4adc47095b711ce237c953968b03424514a4c88e528c6549421f8083010240aca27912f11ba0ef441197151136381c7b790db0d0e1a147d59388ae2b2394b8a92cb24c70bac931568ba69e237c47092a72b6e239c43f8571113e456439a872d11ba181426688232c525a2c8dd8eb11c3a4324b0c534fa22e4d3ca3b88e52cca307468e878311c21df447193af14ea41b462e8c71256e3c6464d8b772b6e302c53091eb11be2bec9539297297a45ec8f991191e8a584c8ff921920f65b6c97791d925d62b94797808311ca02048979715014a5244175957a9e5f33f4a5b952f26ba3cbc6d192332ee1476663888e320da31745bb91eb14ea4a5ca5e917b2232584c90c92ef193651bc76c8d1d169650fc9ae952f22b643ec8e98ae52d4247646d192332ee14d3ea3b911718e24adc78c8c9b16ee2384adb8c0b14c247ac46f8afb254e46b4a5e8a7523e64ebc8bd8f452232584c9f0934f034254948a2843f29324afca2788e528c63074aa596ad1a3a237457283bd099a208cb7b8df3229e238c62e864f20da4864b808eb124064bbc7978ea726ba4e4ca978cfd296d4d3e5bb8c0b14c247ac46f91ad297a47cc7a288e1275e29d48bd91192c264f8495b8b4b287e304ca4d95a51c66518c9ae8f79193651bc76c88e1256e237ca318d1d2b6e2bec6388b77269e237457283bd10465bdc6f988e318ba54bc327906d22b65c0487d96ab239d4adeadb9753256d474647288df2a4a23848e894e0aea7239c43f9752a56f4adcadb88e72eae5524be68e2f20ca1ea4a7890a511ca429c21f8e88a9e356dc47397cd0f5238bca78975720564adc43f88e111be06849539525228a10fca4c944f1f06237c47092b725d93e0e9ac8f8321b61a1c34293892eca4f34b33964f0d224afabe6d47729e24adc47088df03424a9ca9294e122895d5ea3b8d1d11ca53c495b88e12b6e239c46f92a725da54949d2975729c21ea4be654e18106237c97681a111ca538418d9393225236cc6f58de51e1e397c7938040a9e351dcadb88e70f5256dc47394f1113e5d1c88b8b771816447c53091eb1696477c7a288df235a52f481a961327c23074aa596ad11c24a9c2b892b7193621fc676951322b2317468e921914ea4ebc3cb917b287e4d7463294a7087e4b24b0c93731c5e23947e3902519fa375c96554f198e25d1c88b8b771816447c53091eb1696477c7a288df235a52f481a961327c23074aa596ad11c24a9cadb88e70ae24adc64d8ced11ca347453a93af22f653c4a1f8ec50636304c9ae8e3322de3de4905946f1e325a2ca1190ff1dc6479c8838d151c5e395ca989546ae8f238446f92b725d94a9e06097eaa3a32384a5492eaa56f56dc4738e2f256e474485295b711ce4adc8e892a711ca1ebc43f88e111be4e949759757293252a4a278f831136199c46e96912e8e13344118691274e3874a4251d1a56e4a9c68e88e50f5e23848e8843f295251dcbe651d1a54e2394975947711bd5f3688b8c1d275e29d464d95b711ce21fc5bb8c0b14c247ac46f8afb274a4a5ca4c94bd22f6513c8f991191e8a584c8ff954b2d5a5f34a3c88dd15ca3d84b8091d09d133a2485d9665257e3ac420992a92086180430487992c493c4e6768c6723ee31e4a378f1328a6447493e52b791ca077c95387af2b6e239c43f9665256e10fc766947711bd3b3695f88e511c24e9405f832129323b32953cd1d11ca1ebc64d8ced16ee2384adb88e7181629848f58b4b223e15c48ef8f45254e5524a898c5d2b02307488b91ff20f6370ca548a7519fa4ebc94b8f19297a45ec81a9077287e4dc2953d477275e2ddc6058b4b14c247ac88f91df1e8a56dc47392a7222e30748ff8c711a3a1ebc64d8ced15f646b453a94bd22f640d483b943f2a96304c9ae96ad1ef238cc906946f2632))))) (q (q (q (ReplayFast.packedGroup 6 0x4d6460e8c9b113e2ddcabb8c0b2e524e6c9658ced104a1ebca549481241653347e58eb326aa49a42d3957f1e8e4bf4789944728e2199c27090d4ae3b33f478c94710cce317463291f72e3a4934676927d20525a8441b8f471ece57c41e29426a567238c378887d0f52456286ad0d52565488646f964b11c203e4473889f2aee4bb43d7922111c61bc443e9158a44329848f58b37262e302c5bb8f45241e237c57d91ad2636584c9f0964b11c203b45a58b3f16a64ebc53a8f6528be304ca4d95a501ee03d407c922119da347464d95772f5e237c47288e1017e562c85357af99fa3c64a388c5d29665c74632919f2ca5544667e8f192a21592eb2588e4a51f230c2c0928f0d065ebc93f92f7253e5dbc7ac53bfa4064efab25d64b223256dc47387a9113a16047b98f5311864fd438688dd2dd20ef42fe88230f9e384a88cd11911b9544668e8c9b2a225742b9bcf191a3a493288cd64b223213fc2fe973710460ef4adb88e729de460c1e790a90c3646648af92e7201a193c343965d1be61e749f85119a23256dc473964b087617f430b8ffb1a3a460c9d78afb14ea3f146388a6123d6237c8d694bd23e6302c5ba8f452d8e2cdc98d961327c25bdc62e907b11c641b49018823077a326c5728dd329664bbca378ed921f6592cadb88e7087617f42c086172312208c1de96651be63ebc32784171f6e227426d90310b6543ee9ae952f22b63c643d490fb22d2474c67e96a127c62c3499495012e0214548068ee11dfd47269ee83bd23124aca7e2d1191046592c2fe83bd2b6e239c21d96f726b246243cb88e31f8a07d444f8617083a4e847fd850524d6472481790010f524ace471879711ce3ab47f084192566450c8ac873d217e09c4a5191850f0637cabc1c8e72f061c1caa74ee1857a0c6c770926b25e644a475a9262af075e0c6fa8edca23329848f588df15f646b4a5e91f31936592cadb8c0b14ea4ebc8bd911923ea559460e91172dee47fc4718c5d20f641b49638c712d8e480c59b8e911696460c5a990e91a3a3d3490c92ef27765594b7b88e320da4b1c6388c5d14c247ac46f91ad297a29d49d7917b22323a445a58b532c965b1c59b90e91e9a48649778c0b23e647d460e911723fe41ec9018c9b28de3b648c18d1d2dee4ebc57d88df2c9656dc5308ae5224633b4909952f25e24d729ddccfd296e54bc9ae9647277653d457290229d23237cb2592c72d8e2cdcab296f718e217f4748956511be592c96396c72c16412c59b96f711c641b462e8c0b14c247ac57d91ad297a47cc53a93af22f644648fa8c1d222e47fc83d8c71240607d464d8ae5273a5b0490c92ef28de3b648918ced2c6e54bc9ae9023230653d2748cd1d2b6e239c3d48f1919fa412c471906d18ba302c53091eb11be46b4a5e91f314ea4ebc8bd911923ea307488b91ff20f6480c0fa964b0876326c572939d2d8248649778e9119da5fa48e596bd2446408444e9690a58f5bdc47181f52c96462421d8823077a56dc47392c70f2e4d647e293632c965ddc46f80bf03421e5c21d8f911dd15ddeadb88e711361ea4b25843b0bfa5a443c0877b2eed4d8eb9a93632d6a460c6e0864f1df15596b259707226e238ab25c8e511ba592c875877710460ef4ab291710d065e8494f916325a214d4b4a5565aaca2ddc53091eb269e2cdc9078ae524124c6cb098a751ba6302c609949b262e3d149f095a51c664ebc63888dd2b6e237c57d939519fa3c64845934f272a238446f80bf15f655945bb8a6114ea374c6058c13275e592cadb8e4111be0c8447080bf2c9610f446e87772b6e239c97593a52f2e06548f196b711be0684ac4877711ba09fc1448683282a515c95a97052e9d39068cf96532261422e9ae96f71ef2238c62e906d18ca43cc63c8ed9211623741de88232c961a0c72096990eee3ffcadb88e70f52238405f843d03425e5cb589691093a224444b9059116e5932845d19f2d4234748e9904922d144c66058a7515ca374c60991eb166e483c904931b2c26526c7bc8f1919fa4c5c7a293e12b4a38cc46e88e71a3a5444676920d2262422c87996f726094e5657d956516ee29848f5934f166e483c57292092636584c53a8dd31816304ca4d93171e8a4f84ad28e33275e31c4b2588dd10462384adb93951696467cb298f791fa641b4a5c956511ba592c46f88e1017e0abc0ef843d0eee208c1de86832dee43b43c996991cfe238c32a86e10d6e07d483893ed007642ec75f8f812912528420f827f2bee510aa5ccc1d2d42445c34196f721da57cc63394b92d32317432a8c791db21b848e990491a3a549c90994dd19da368c919975928353f4e41183bd11c6194c7e9539591be0c6c47080bf2c9610f43bb88dd10460ef40d09797272a5ac48f196b70d064a7c7ec84c9204e3fcca1b50eb9046191c875514d933245328cac1ff2329559646e95b711ce592c1de87770d063ffc4118e412d324d643c687032a5222dc45e95651d5221c43d497bb1fed505646e882311c6518ca0a4f139e26445c7a4564b9a3a4d3c5bb8ae514c229d46e991eb166e483c904931b2c26302c609949b262e3d149f095a511ba5bdc4718c5d29665b6cb258f4f15f6237c47088e5275e56dc473889f1936208c1de81f50f52199cb0495b711ce1ea446e96f711c607d447288e12c963d3c46f80bf0f2e) (ReplayFast.packedGroup 6 0x47d48ff907b24063a3467e8c9b2e6e472447181f511ca592c076817d01ea03dc9118fe9204252ac46e573796ea584c90c92ef2e6e54bc79b935ca26f472421d88e311ca592cabb9137254a4724746843b21f2472447281df055e238c0fa964b221203ccb32829529562372884d2b311c641b46388c5d14c247ac59b93171816472474688e5226e2dd47a2920f235a4c6cb0993e120f6480c59f8afb275e29d467e8c9b2c9644245a590e916a6517c60994b325de5cdca97919f2ca54a9630b92a5215a2372952cd1d11c64acc80d8b4b11ce29848f58b37262e302c8e4913716ea3d149d78a7520da317464d8c71241e592c57d929721d22cfc98d8e9b16a64f84a2f907b182652cc90192ef28de3b64a68919f2ca543e66e486c32a15442646f832101e205140a1910921f207acb6692a49d1b3a344725273ad42415a746d1c91d1a56fcb25861724e64414adf905d2392185c8c1941320fe2372a09ca7515f6504cb7b88dca82734748e48ed72826441464d92b311c641b46388c0b183a2dd453091eb166e483c8d6931b2c26552c88b8c5d200e4bbc98b8f4523fe5ab4901946f1db24ebc46e8ae51e6e0ef441196f326ba54bc8ad90572d4247545858b0d271e5404b8085150ad2490432791bb0fbe3a846f95273a50241a493988dca0bb592c95991c903be59940e782af2b7e55dc82e829525962374a55c6172c9655dc1de882324ba52ac8278fed231237cc7568e2b0c9e3e8485d52cb86de47ee0a1825ca20b2394959964b239205f407a80f7244603b45a580f911ce05ec64d8c7123d62cdc98b920f2aee302ca09905d051a1e741578e8d14ea4ebc21d8617252e4414b0c8b3f26362d4c8fa91fb1a3a4b2cb94948119da4d54abf97b52d82238c62e906d20f6486490192ef241651bc909952f26ba43a4b2357b58ca621f4be551c9a392592c47080f911ce03dc49180f52aee45c4bda911714c247ac59b931718162ddc7a288e12c9603e447391c9261e30748ff917101ee03d464d92b318e2483c4728d1d2e52488c05f831b19da4b2c53a939b2aaa52a4a4093af1fd2404c75992970f0637a40d3931b25fa584c6f9954b0ca6191cb5688e318ba41b47e5829924324814977902d241651bc20b92131d5a54bca77935d15ce3ccabdacdc920ba1ea444e865d0cc656f447297b50d761ae431090d729de2372bdac8e1244602fcbda97dd25c6554a987c2af2c96238407a80f7261e472407c88e72aee5cecb2588e101ea03dc9878f97055e472407c88e71246239418c958b2b764f7c853828d01925acc47182112f9e55547d8865310fa477480887af1be6388c22e84650d7a4faab9dcdc920ba1b0cb9d950aab1723940bc958aa077239418c8f9725da02fca549555214e4bf481d51c99a3a302c5bb8a6123d62cdc9078afb235a4c6cb0991c9183a552c959964b11c203b45a58b3f16a64ebc53a8f6528be304c9ae8f79222e4c5c7a293e12d5a326c63888dd233e5bdcb5088e318ba54bc8369336a0af31c482b51c994c247ac59b931718162ddc7a2920f11be2bec8d6931b2c264f84b2588e101da2d2c59f8b5301f2326c95991c919fa3c6468e946319da29d49d78f6528be304ca4d95a51ca2467cb2951c9855e592c47080f501ee4c3c46f832711ca4bb4b8994a9104a3e5c97e8fcb207740ec6f952b3a5664724a02964b2aee543c07988a72dc3112446e88232dc14726b259577239203cc95588e52f52238cb7b88dcaf533474b2591c901e65ea44538c0b14c247ac57d91ad166e483c98d8e9b1f323074aa593172e6a2dd47a293e1222e5ab45a58b3f16a64accabb8a7523064ebc21d8617083a5d146f38f651ede4e847db945f2c664d7462e91f918ca47dcb259577239203cc45392b31bce5d147e393af1e3233f4b9a8b751936298446e919f21de5a8435f8ed31ece49c2bd4c8df06364724167964b250203fc95997a921c24bcc75c88dd104a17f4bf384c327ba185cb6b4f99a392592c07992b30876229c9d086c111ba43be41185fd077a592cabb843b0c2e5d148778de725cd472695988dd2dee238cb2595770cce239c44d87a926b223741de85fd104607d48e485051f3253b2b9ad64b2aee4acc07c80ed02f605cc746941991ce227c7a7843b0c2e5064b9a93a1223613941e8922d1dee42247b3514d91ce45348a9519591ca465432a92b511b94ace47092b32c9603b4abb92aaa567592c47080f901da03dc07a957711be4acc9cb88df2c9655dc47080f901da03dc95980f511ca44e4a9453978eee1a0cbee878d11ce227c38188e5017e10f49cb9223116e22f48ba843d0d06239405f831b259652a4aaa94cd22764af494f51758f52199c8ac95e32b7a45d4438861121965e747c7552991c21e3434188e7113e1c0c4728321017e10f4a9488b7117a4bb4aaa87af22b221c4b9688e5064202fcaaa843d0eee1a0cbee958b299a4bf489d92bd25cd5cb6af195bd0cce189c308929f22ea5cb47ea8ff10d92508474991a0a567592c47080f911ce227cabb92b318162ddc53091eb166e483c46f91ad2636584c9108c1d2a964c5c7a293e1222e5ab4b2588e101f2239c64d80ed16962cfc5a9889f01ee03d4abb88e51a3a02fc9118a75275e3d94a2f935d23f25b6cb8e96db11ca1e5cb2588e101da107407a80f7244602fc68e80f911ce)) (q (ReplayFast.packedGroup 6 0x514e1808fe8a7cb238c14f93a2a42b039c90a4e4faca2393c47054b3a9664cac97793e528de31e4a298ed92c3a4b5470d96e7268a3b8a974c6870d063fa2b28d651276223727b9d1591ee60844974561b8f26237c1e7961b277a19749b28f752006389ab41c7932d055946b28975311c65f6c46e4fb391c61be47d990af2a6d5d4eba9949711c95d4eba9829f00fe452c7f48f2d0d0e4b8cbe8554d9ede5532ba9d6512ea55f4603f965111ce22742b888e5017e393ca5694cd1e8603d4be8962b24463c8290ac0df1d5d42169e99084a4b741b4638925b2f0651bc76c93e52429471e47393cb278d598e37f86fd2cc5485663c94532c3a485487f8ee323ce3c64b73544ba896471c75652bb8f5e1ea495d5479aad65b9a70cce1928f257eca2f50e5a1ca25647825111a2da02fc8885459841e03dca2c511191c2230c88851e99a2a47a290ecd1524395b9e68a96e69c37347470d50ff9a3a43fab56d6ad240d480eb569202a9b353644704ea39d465d42b63d6c711ce592c0798f4ead8f3d3cb2580f32d8e4a9c997954f0e12566a7a7c8e52d8e3d3cb63932f11be4a9c9ac8dbb08764e829acd64b265e4a9c9ac85f911be3e6c9409068a6b3239c95396c726b24734997535991ba4cbc95385f911be239c7cd96c72c964d64abb817328314d6621d9359288249acb1056c7a65e4a9cb63947711bd4a9eb2588e101f24a9c99797d711b94a9e47288e12c9603b457288dd11c641b468e92a718ba2ddc53091eb14ea4ebc9048f4f11be4a5ca5e973f2c2648649978afb22f650fc9ae8c6523ee445c60e8c0b1696447c8ef8f4523fe41ecb6d841d11ce227c470964b2aee21fc86f8c9b29f252dc4118ec4a96f33f43d494b722b249f439696a12376465c6d554f9a8de4cbc26688e710fe18149538a7514c24ebc7a7929715f645eca1f935d18ca2d2cb25957719da4834a7c8ed30f5258a47b096a125b25404b5550df91ba208c9978605077a592cabb87770d0610f486f9311212d482646e88e12c9603b490488e7106a3e2a904c8e320da31c49538c5d16ee29848f58ae5241252f4b9f961324324bbc88b8c1d18162d2c997911f23be3d148ff907b24062bec53a8f15287e4d7463290f31db24ebc68e83bd1046484c8ec88e7265e21fc1de964b2aee1ddc76586831bf210f4b5194291ee6127483951d999364764a978783237a456c6f9840120ae193cb8096ab2d41484e99788e320da31c49538c5d16ee29848f59209297a5cfcb09921925de445c60e8c0b1696447c8ef8f4523fe41ec9018a751e2a50fc9ae8c6521e63b6467692132ea64cba909cc9b2a5e484a7c5d32f1f1618849539307265d4a9e953932f2fae2372953c8e5254e23849f088e304024cbca3b88df2d8e5fac8b6964b087642ac0799630a54f4f8407c964aaf0731c483692eea7c34f84ba9932ea7c34f84997947711bd4f869f0932f2d8e23744119782a7c331745bb8c0b2c964cbc0898b5f14c247ac47080ed1696477c7a28a75275e4a5ca5e973f2c264f8483d8321254e077caaa88e710fe238cabb88dd15ca51dc1de84cd0c0a478457d943f182652ccb6d946325da1ebc92a951111c2077c81d5511aa2238048fb92d918ca54046d4532fa65e239cb2580f911c244dcb7088bb118243aab70d137265e239cb2580f911c255dca6c88dca1d744dc46e90eb226e1a0cb25932f11ce03e447080f311ba5b846fc8e6d112a54cc7ea532fa65e44dcb2595771f5e4cbcb3691369f5f238407c86f9278d39b689b84490d061ddc1de85fd1046425a997d137265e230c3bb8e6d1f5d4cbe4728c5d265e2ddc8f58b37241e45c48d6931b2c264864b2588e101da2d2c59f8b53017e445c60e931718163d148ff907b01ee03d407c92b311c641b489b86830eee31c4abb90e9087a1e4ca2f922326ba3194af192b311c641b46388c5d265e2ddc8f58b37241e45c48d6931b2c2648649779117183a4c5c6058f4523fe41ec901964b11c203b45a58b3f16a6517c9ae8c6521e63b6463c80f701ea488c05f80f9226e0c6caaa95f31e8e5a848e990492b1d578e67e8f190f522274af18f730c22189443b88711faa36d46768d1d277d563e68e97292b1d4cbe472932f226e3e7cb25951f01ea03dc89c928e9f3f592c47080ed265e44dc7cf88dca65f4cbcb8388dcab1f33b4909532f91ca44dc3bb932f118639b47d7c8dd077a17f48c48faea65f238c6058b77166e237c8d68b3f2c9623840768b4b16a60c840ef80bf2aaa44dc3bb8683265e54d460990e91e8e563c07c92b3055e23748988df9039e465437096ef03dd43a69d790e8a26f44dcb7b88dca26f4acc471906d18e244dc62e91eb166e483c9d78a75252e4c6cb2591c911ce3a6c90c92ef222e3074605931723ea47fc83d9203193651bc76c8b3f20362d2c5a980f916ea43a4a2f935d1a3a53428e4d1c908764acc47181f51d1a592c3d4889d2e6e3724a85966f0cd21e740a291faae6f4acc471906d18e2317488b9137183a302c53091eb166e4c5c90793af14ea4a5c98d91f523fe41ec9018b3f1d1a3c6467e8c9b2c962becb9b80f301f23a6c5a58b7524322d4c8748d1d25de517ca37935d1db254bc908961d1a2a4c7c9998cf3233e49cab9bd2b311c641b46388c5d222e44dc60e8c0b14c247ac59b9317241e4ebc53a92972636) (ReplayFast.packedGroup 6 0x581c100970329ae01e48588e3b24ea4f9432a805b069a0a7c8c28f1b236a567c79186170b0222740f2928124465b34ad583451d6e36f47c088dd1ce63aec94191891096216c84e8ead244e416c71b95ed2ac23ac2b03d1130f3a08f41a296070f5246ecae98e652b7a0c6c97997cb109644faae9c6172ba5535e100970300b60d3493a829f230a535c1499281047a08fc1a28f51216146d621d8f22ac0f07e4b81805b053e0b141a680ff01fa4a04b0391b5246206fc11d82369e473c6c47053b390464eca730c8df09ae398271dc8dd1e36237c71d88df11c213fcacf86150b023c8c47181f92d8e53bcb81908f079e0b3c1b2943b2b5603fc07e8eb924024624b2e4e3b91c2160430a843b11864a0a791cf231e3623829d9c3bb1be53c8e46f959f0c2a160443e8f2327661ea421d8e3b1e36470c46f84e309fe185441a934129ee3e94785851d2bb9567eacf96f711b93d4603c8f50ae07365c6cc9702ab3f5b1c47182012b3e42dc7fa972b05ae0b64b81c1e72e05567e78d959f11ba41fc46f559fa2225b1a722ce452b3d3f5e97292e6ad2b237c1e786212d2a3f5c26e9568a863451ca1880c72165444693d88dd22223c6c9c285811db1444693d9111113a5d6c47094ad2aee5f4c3b293c711c607d407a80f7244655dc03f88e3053e4aec7b988e72d8e230c45b88bd132a1dacb0d88711332212496d807f0caa1a0c47281932bae22743c980bf299a4ed47a180f525360c6c91190292aaa533c36e8ea5269216bc7b78e531cb21f6294dc0bf299a1954341889d2b7a4a6c7c48f6f2b82533c41b92232aa95f4ebad88e124f64444a569497113a2374be982110df21c348ed88e31f664aecbe986f911c61d8c3ac80f501ee488cabb807f11ba3dcc96d865510460ef434f575ba4f6227446e858111864534385870d2eb5476e3c9927b2222476c21e88dd2572230c45b88bd0eb61da4470943528c601fcabb80f501ee5334ad6901324465ca49b79029106e52d40688ec92d2e3acc8bc909d2216545c7ff9348ad2f2384a1a80f72e5203d4911807f24f644440c994cd2aee227446e9697225e3ae4b0e97651f12543426d909d27fa0ed475292cca5731e4c93d91111c9e476c44e843d11ba4ea40c9807f299a4ae49158d951e8603dc02891c528b24a4cb5785812242107c1e883cf078a067488a85ad2626139492f932102d23b0496b8eb511ba1a1c1de877721425d6a96bd36f25ae52d490a9176a45749ec727843d2456079c91180972e7a5422915d2b900fe393c0c991db24f610f49b7973d11c648ac14f805b06b24a2c0e09325230a501c158826d26aa3abc04c8dc71b9a04846d396eb267a5c4a95cd27b087a58743418f30a4f749ec473938511ba4ae491a92b90eca239c78d88dd2a7255dca6c5235a31248d43ac868311ce10f446e81e703ca09f414592812d4e4fa4bcf834d00b642c491e94332dbd48d691a88e324ba3b9a91ac76511ce3c6c21e88dd053e0d3402d923524ba185ca6c8ee72e3648dc8c2947b047a01f494556a791c65a9c92e8ee6aa1b543487052b991ba5c1c95c523d91ba49743298823247a1dc434181e72d4e3db497f8ead28961b6475a8eb128f6132484c52b9a4f6239c471829f069a016c8c292b911c6406c473834d00b649ec14f918527ca195434193851e3610f446e9577250203f4a6091890f26536430b875b117640dc454823d25164a8497f8eb91d4a16b492e9326a06f238c4739385053e185c8c4834d00b6461413893e50caa4fa481b90551b321ebca8d88232e4249748dd96dd2f7e3ab4758900b244d4ae695c901505ae0b64122823d25423bcc795527b841a239a7d9c29f1f65421647081932109564685f95911baa49eaa22c3cf0f2651143658e791c4d4a1e85b9286a46b0a7c47380792dbe48d41298296a6ab01f49aa55098326238cb0e9508aa97445c60e8c0b18e2552c90196ad20da52729b2d6f711b93c9679288e6afa703e44739577113a45326e2c8e3069a07e48c255618f525582b0dc7932c31407e8b684ff203d3f367e6961a9e733ce46e297d326c93e263c98f891c6e4dea79cc45708a64ed278dc8e52d8e01fc78d8e031c0a0f141068f3920de470434397dc9e733ce485e80bf1f0e237a85ecf1b078a381470196c71e7242f405f90e711bd3ce6b63807f1e7253349bb50e788c610ec79c916d21cd3c6e78d88e32dee237278dd6c72ca201fc78d88df017e53349c2843b040252c49b495c72746195417688dd1c12208c75892bb2db94e8e34396c7053e08049d1945711b94da6b63965129623b7c100807f1e36237c05f94cd270a10eca6b93690f3a4d5c46e88231c161ebc1629241219e1f6432a93e49c175b1c03f820126d21e7402d829f069a03e40c992b928761a0c7928f31047a461278dc8dd2d8e01fc7c38f1a9c13382470586871d013e1e313861b1f0d3c6e78d96f711c53c6eb63965101f2064c03f820129620a7c78d8edf266a0f3c7fe933b2d8e4fbc41a83cf00fe080414f93350cba3eea99dc41124824cec75884d92879371622b8453228d51ce473887d279651ca6e3cdc71b8a0482727ce4f2d8d36963d49766a68f07d49a35509a6165422a03d30b280e3aaabecd7d911c1369e6d38da52d9245cab0ec8e3037e48aa91cc1e524714d560f380c326a93b6647088c329b1))) (q (q (ReplayFast.packedGroup 6 0x237c05f84db286a0a7c9c181f52cfa4b0c97497d926a6434c72283cb0bc6112c9f35435aaee4f94b31923b11c555deb6395771f3a3654a1a916d1bb14566ae79159017e45b46ec5159ad8e573c9f788e322b23656b6395771f3a52b28acd66327ca48eab30d66327ca59848ac4d979b2e36546cc93d32cc64f9491d4e619cc251126cbd6c71b32079c6cb88e32e3e44449d888dc9b3b598c9f2923aa7a75b1cabb8f9d27a5366eb638d9b1b3a03d49e95663acc64d94471566391ca4d9446e93b12d8e598cae7807f0422208c0c983bd26ea5c0c9c1930b25ba0a7c149805b0f3a1a1c9f291b71f3a48fcbb385cf0bc617847229188aecf3e749f28e3b2ecd48feb638f9d2b9e01fc96e868727ca469491f865528f25df48c18e651edd46268c48f9d10464f94843915d25ce3f5c26183c50c8e3a2ab31d6c722224ec446e55cfab9e2372b3ccf9d27ca48ecb3c96629dd31cd47745383ad8e36646ce81e5270559de60e967719fa23847948c9b18ba302c88b932aab9f238430b8f9d27ca5bcc28285072b9e4e243438e02a7135b1c47086172de6141c2828f9d1e524e24472843b16ea2d2c85688df1c9e2cdc53a925b2c26531cb9c91c718ba3aacb6388e11e5223940fa94c72e0601e489796c711c210ec30b96f322da5bdc02d829f03ea4ee4ae395870caa5a3c9728dc09d573aacb1a959d1d464b3c60e81f520da326c9f291130f3a58646ff909d083a167c6388b612e1254d49c8509dad8e2384794938911ca185cb79850708763e74a6397390f5e42740fa91132bbe57543ce96192b8e122c35f8dc0ab9f238cae79472a713238447286172de610ec7ce8505215a237c701916d0876185c7ce93e50d0e4e248269009082e0c6c7b393132b41380e47086170876571cb7985070a0a37047018e0525ca56843239326a98f5b1c47086170876571c0fa829f1ba2531c99a96191b81496ea2d920f2b3a4c6a6e0c82311c2185c7ce93e5077a17f48438dc09d575b1c4708f29268d5026a048eaa9e533ca492d88df11ba4de4a5d927b2d26239a92dd6c722222392995d32b24b5459eb63819901c602248b35391a7225e0ca375295a4f64a544735479a4f651e2a39d27b28e5564693d959111cd4f9693d93e4acc749ecb31525ba4f6496a8e3d27b238d453693d914c9bff49ec6ff88e69ba349ec6e84f85a4f63e12b4ed27b2d394ede93d93b6ab9f49ecae754bba4f652eaa0fd27b283d4b6e93d92da9ecf49ec7b34ed7a4f63b5aa95d27b2a553dfe93d8f7eade749ecb794f25a4f63c92798d27b1e614f9e93d93e6a79749ec9e553a9a4f64ea291dd27b2475427693d909d11cd426e93d909a9fc349ec7f054d7a4f6535a7ced27b1f393dd693d8f749c7749ec71d5475a4f651d28acd27b22b1454e93d9152ae1b49ecb864f299e5249ee47288dd24f64ec2899d1332716237a9d2c8e101da4e94472546f99da51bc9068cfd19da3c6490856519c9e237cb2888e111ba13fc6ec524f98ba238c836924ea8f30bb4a0f527ba4f623728b3c15122cd48469089478a4f75b1c93d820d1b8a4374b63927b041a371488981e71c9e0794afe868723d24e1493a925d21623ab432392e51046494cb6e86631e322d2c94093ad183a56fc67e8c0b222e326c78d8b75166e366c90e8dbd05b251ec4718c5b2646415485f8e71115257246388e85284e58d483091ad2c263a8caa550dda1ba5bdc471554ba59e552ca9a94b2a1635b1c93d820d1b8a444c0f381e52bfa208c94093851d6a488c85896cd28f6487482a90bf11c6194ca698edf20b6462a6e2c20d23d24e146e2905505b24ad495092231d6a5b92950c20d1c9e371482a82c510463c6467682d72d8e0b6495087af14ea1e74adf8cfd24f64eb464d8f1b16ea4e147f4971f244a238c62d96ff0ca64ecc6f98fa722163cd4638866704ae3d8cb6f91bb21625b34758917908260f44b7d8fbb0946129471f883110565e9a79ad117183a302c59b945b241e3cd47a291ff2e12482c908959d2636584c90c92ef28de55acb7391e6a56b08346e2905505ae5b1c16c92a124f61a0432392b51b8a079c9f496f711c54ad67f492252569371611e96f72d8e238c14f805b1b8951e6a3c8e1aa3d34e148c488dca43b366c100834d01fa51ea8f3d1e7243a47a270dd1e71c3643faa18d43111c148feb28923e9b4b0d346d288e6a1cb439446f54a1840a528291cc20b24715176b28945ca70b4e14b635275ad8e083493a9286a943195438c94a0a5bb188496e94cca3cf479c77153d391c24f4ca56563591be393c59b9634aca35944b6351e7a3ce49d49a2527ba4ea49ea9f2c89d11cd52ce93a94b2acc7598c4734e1ba4ea386a90ed27524393e167c288e6abfb49d4afe55cfab9e239aa5dd4bb11cd507ea0f88e6a5b74b6c4734f679ece239aadfd2752b7d3b5e76b88e6aa5754ac4734f7f9efe239ab79d6f311cd3cc679888e6a8f749d4a3d53e9a4ea4fa29e5d3cb11cd4ea69d488e6a0ab49d482a509ba136239a7f0cfe111cd535e37f88e69eeb1bf44734e3b8f52239ab86c8b911cd39162088e450b5949d647292752e1a238a93ad6c724ea38ec9d652759c7649d294ac6170b02227476b92951ee938ee8888e3aa4eb38ec02d834d24ea080414f918504e25c0ca6b807921624f9432a91b52b3e3c8c30b8581113a) (ReplayFast.packedGroup 5 0x46147088ddd2662237427f850712f22becace8ea32636584c76b924924822b94b2a8e1920a2493c8a985df2e1a3c028a9d6c711c607d414f88e11f3a4f948a993b7275259dc22a94c91c2a1f8c99a8e1ea4934ec4b2888e109fe23940fa8e3b1e52573cb63809d02a644f4134826d216e45b402d829f2e064924b63865503364674090882528f149269248f81033252d4979910d1baa04eca044f818caa048441194789daf5b1ca4b88e12de62394b3c88e303ea016c14f91a5230a23749d882710caa3b5c71d8f811d764904a0793550336467441296dd26854d56ae796c726aa459cb2888e109fe44f4471826904da45b402d829f249252d4772906b1d8e0f446e885df2a564bcc0439590aa574cd4a9593ec9e03573c92083c5292e238476b8f012bb212542b085a31d854bce97981e524854976a4b88e124ba2372b79d4972de62372921d5cf2d8e42dc92188231dbe507c96d87daacf3525c4709679292e48ec7ba94d72b9e23844728f9d27ba497446e53dda7ba23749359797228148eea4b88e11f3a4f9491d5497ab9e5b1c07693e511ca525c46f8dd922da52b49228f9d0bc2142c286813328ba3e749f293cb24755176471805b1b4a51726ecd5cf2d8e2394a4b8dd89e535b1cae78f2911c2064c7e693a511be0f3c47280ed1d7250c49f788e300fe42143138f2522da3ad446e93791f093ae6b638f2911c201fcae796c71e52238446e8eb903264e9446f83cf01da451c80f8627106a400c79c968322561974b6395cf1e5223840c993a511be0f3c341954ca7df1a0c9f788e49f9b3f344718683087a1e4c7984fcd9f9a239296dc65525b53f3634193efab9e5b1c79488e101da064ca4b807f27de451c46e86271f99573e47288dd2d8e573c8ac83cf11be02fc6ca911100fe55dc9c18d9d11c555deae79159079e237c05f8d952aee5b1cae7807f25ba45641e788df017e36549f29663229a365cbec85e31c8a173c2f0895b053e0ef49749188aaef36744715159ad8e573c88891591b2e01fc96e966327ca55dc46f80bf1b2a5c1c14f93832cfa4ba4bec90d3229a5c3494a5707ae0e238aabbd6c7222255dc6cb95cf00fe426c8b684ff1b2a5f649c181e511c651d4b30509b89c65b1cae7915900fe4b749f2909b106a4ec4b4d80bf0a96153c6ca97d51efe557a888d6c722224ec446e5577ad8e4564ae7807f25ba4f9441b9577286a10f488888dd11be5a541e78e60a86b50d4471957727ca598c91d5435ad8e4f94abb95cf00fe4b74a1a883722b2365cb31829f270659f4a2992e92fb24c248a68dff0bc251b2a1ad6c72b9e55dc41b8d9700fe4b74b3193e509c6)) (q (ReplayFast.packedGroup 3 0x59e4b7988dd2c3a23949d881e72e5d4ec6ae796c71e5259e447196f32c3a23949d891cb2e3d4ec69d888dcac3b5b1c105961cae5f5b1cae796f311ca5cbc9d856f3ad8e3ca4b3c96f311ca4d1c47156f39e52573cb6396f32ca22cdc71d967911c60a7c62e949711c223947ce8b7527ca29d4a2d920f03ea497483690b7234a42fc1ab8da52d3a5c342e685df2e063c047f08c712b3a3a8c98d97092c26237457293b109fe503c89e8afb0caa5284b2a917f22663864b3b94812472490a7f0cfe107963ba2780cf0111b94696b63949711c24974b3c88e303ea594459b8a7528b6483cb79805b1c760a7c62e8b75234a) (q (ReplayFast.packedGroup 2 0x185c8c196789e53239479495cf2d8e42dc47080ed00fe52b49c18e5ca16f573cb638f2911c203b403f8193216e540c4728d9b295a451c8b688dd24464a243138fe922261e74471877f11be0f3ca3a88230ca64ecc6f98e3d1046237c1e7883521ca3d7c71d851f26f9540eae796c711c203b4a8188e4acf3) (ReplayFast.packedGroup 0 0x1e52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00000a00000800000a000000004000000088010000020100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00000a00000800000a000000004000000088010000020100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00000a00000800000a000000004000000088010000020100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 53, 76, 87, 91, 122, 157, 159, 183, 205, 207, 229, 231, 234] 0x4a00000a00000800000a000000004000000088010000020100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
