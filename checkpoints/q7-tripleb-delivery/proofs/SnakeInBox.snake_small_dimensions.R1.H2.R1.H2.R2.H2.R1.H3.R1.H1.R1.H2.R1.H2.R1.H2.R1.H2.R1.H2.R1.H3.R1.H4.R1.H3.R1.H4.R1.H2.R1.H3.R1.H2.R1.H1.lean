import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc7d8830e)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc568ab)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c437869) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd5da4346)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19226444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb7d68236)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f478881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xee5d5254)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xea1941a825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x122814)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043e841) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc6d8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x112a23)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe75c738c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d439865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcbd9031e)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x104a07) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be35c678c7)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x128820)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61cc29833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xde1ac33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd9dac248)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1121df)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf1ddc256)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635469853)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x123816)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4781f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeadce252)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdfdb824c)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e434859) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc024e)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2f45682d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10d197) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd7da8248)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x85)) (.fork (leaf 0x1c22844f89d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b8a6)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1942682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1181ed)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd1d9c244)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x20220438841) (leaf 0x1378be))) (.fork (.fork (leaf 0x105145) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be2844f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1298a2)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d432835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12681c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12620c09803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf7de825a)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b435865) (leaf 0x130830))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a452889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c54869)) (.fork (leaf 0x1a626c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xcdd94242)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be36c678cb)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5388)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2fc588af) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1b22644a889) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c4568a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2342)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb5d64234)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e25c4781f) (leaf 0x148860))) (.fork (.fork (leaf 0xea19431845) (leaf 0xecdd2254)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc658523e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfb5ef3dc)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c66891)) (.fork (leaf 0xde1b43582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x106a0b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2ec578ab)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61d439853) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2023c4748b1)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x124818)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4e891) (leaf 0x149862))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeedd63aa)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43282d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc568ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x2022043c861) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc838e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629451883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x12d8aa)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c234466891)) (.fork (leaf 0xe21b435865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23a473869)) (.fork (leaf 0x13625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43683d) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee39c6b8c7)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe5dc4250)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12589a)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x15a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x6a054)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12c828)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b4558a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a824)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17e2ec4f89b)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d81b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b924c)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11f80e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x19222424809)) (.fork (leaf 0x10e1a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c234467851)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xe45c124e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x13225c4a889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd8daa248)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbbd702de)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x87)) (.fork (leaf 0x1822844f891) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf0dda256)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b45582b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd259d338)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e2844f88f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe9dcc252)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de39c71867)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc357f2fc)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x18620c21803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf8dea25a)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 9 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xda19416825)) (.fork (leaf 0x1d22c454889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1111e9)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xced96242)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x2022043f841) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe6dc638a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda19426845)) (.fork (leaf 0x1622b45282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4768e9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd55a3344)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x101147) (leaf 0xb6d66234)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc78881)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xeddd4254)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c578a7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc758723e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432829) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc8589310)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2ec568ab)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea35462895)) (.fork (leaf 0x1021c434831) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2c45682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd65a5348)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0x139842))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda19422825) (leaf 0xee5d53a8)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b4558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x122894)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746689d)) (.fork (leaf 0x2022043c871) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1ee3cc738e3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023e47a8b9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe7dc8250)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16629451883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12d82a)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021f43a85d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c678c7)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1288a0)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12581a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x6704e)) (.fork (leaf 0x1c22844e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf25dd256)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc5582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x123896)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb4561234)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x110619268))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683286))) (.fork (.fork (leaf 0x10615d) (leaf 0xdfdb836e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc4d82302)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x15222414809)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc037e)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x111197) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd85a9248)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba56d236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7)) (.fork (leaf 0x14227c4e821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf05d9256)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc35867) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c336)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe95cb252)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d432835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdedb624c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc357f23c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x14620c11803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf85e925a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e234466851)) (.fork (leaf 0xda1ac3284d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x7a0d416825)) (.fork (leaf 0x1722c454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xce595242)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x2022043f879) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be35c63857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722844c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb035e)) (leaf 0x17e2ec5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xf45e1258)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x20230440841)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15224444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb6565234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xed5d3254)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2dc578a7)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe0dba372)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce31c53867)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc6d8623e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe35bf37c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2b44682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4688b1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x124898)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be35c6789f)) (.fork (leaf 0x13623445883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x5)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12b826)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b6354698c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1121ed)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xd159b244)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043c841) (leaf 0x13783e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb155b2b4)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2844f897) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x129822)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b3364)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1d239c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11e88c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xf75e725a)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1422741081d)) (.fork (leaf 0x1722a452889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c64869)) (.fork (leaf 0x1a625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcd593242)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1a233c668cb)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe65c5250)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x72064)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12c8a8)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x1da2b45582d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd4da2246)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12a8a4)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a899)) (.fork (leaf 0xee1cc33857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f636c5d89b)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe05b9370)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11f88e)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1171a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfb5ef25c)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102a03) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba354668c5)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422744a81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe45c1380)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd95ab248)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1962ac45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x5602c)) (.fork (leaf 0x1c22844f891) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf15db256)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3582f) (leaf 0x131832))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xea5cd252)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12222408809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf95eb25a)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1da1b435865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x15a29416825)) (.fork (leaf 0x1d22e454889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xcf597242)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2022043e879) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c7250)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c4b857)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3345688d)) (.fork (leaf 0x15e29c4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde19c2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x17a2c45688d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15226444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xeddd43a6)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc758730c)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfc5f125c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 17 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ccc5745037939217ca81ac9cb057540ce4e58062a063260429686c8a05f264c3ca88fca05b02641c580faa05720a4418838106a940a63378a650cd9409e2bf89b30e6940961848fcea04717fc336502193a610cc80fc2b705cd407633985f10ca5406e2e685cf13c940666708ce31e6b1e5c15c89d29ff3330c7ee8cc49fe7205440c89e49d4f274c02a82ed1d4e03fa74cc0fb1d3204027facb211646400e29789d49fff2e9c7ed8ba89ff72f1c3058bc89fef2ed450f8bb6a00b2f547f18bd6a0272e4c5c88a1716d1405e07a8b7ca02b40545c68b7d201640548079001171a405c59f8b4f16c24054800900d171a405c5c78b7516ee2da45ae8b4d20262cea805cb53142a2d5280bcb7d166228245995015a02a405c8008b51201e2d0c8058b2f200e2c7c8028ff71ff63ffc8018ff51fe639c47378aae9fe73fcc55e4ff59fea2b2a801d00315a93ffe7ff8ae29ff73fec5794ff79fee2c0a802d0051621405e800900f201a401c8048b6516ce2d4c5aa8b4f167e2d045988b2b16322c2c80b8ffd1ff22bac5768ae715b63cd456c501795f603dc57a5015a002403c8068b7916f62da48088b61169e2d04809cb291642280c591501196d22d4c5088b549e673ccc56b8fd715b13cce7fc8adaa0032d147f08b46a01f40348058b2ca01b403480790011ffa3fe457e8aff15ee2bac5768ae715b63ccc56c500fa0122c32806d0071635402e8059009200a2c3a805d007163940265828fdf160d401e5898fd9162940167fb900116013fde7fd8ff715e13fee7ff8ffb15c13ffe8018fff15a5400e80190051cde39b455650059fe62aea801cff5159140067fb8ffd15dd3fde7fd8ff715bd3fee7ff8ffb15a13ffe7ff90011cda39ac55550019fe62ae27ffcff5158d3ff67fb8ff915b93fde7fd8ff7159d3fee7fd8ffd1cd639a45544ffd9fe62ada7fdcff515893fe67fb8acd1ff23fec7338e6515493fee7f98ab29ff33fd45604ff79fee3fe47348e67154d3fe67f98ab49fef2b0c7fac9cb157d3fce4e38ab09fe3002452c800a9fdf002452b800a9fdb002452a800a9fd70024529800a9fd30024525800a9fcf002451d800a9fcb00144fa80069fc700144f980069fc300144f880069fbf00144f780069fbb00044f680029fb700044f580029fb300044f480029faf00044f380029fab27344e489e09fa7272c4e389de9fa327244e689dc9f9f271c4e589da9f9b002c4e280089f97002c4e180089f93002c4e080089f8f002c4df80089f8b002c4de80089f8726dc0054fc19346002a7dfc94700153ef64a2800a9f77250c0054fb99282002a7dbc93f00153ed649e800a9f6723640054fb191ae002a7d7c8d500153eb6469800a9f571eac0034fa98f52001a7d3c7a7000d3e963d280069f471e8c0034fa18f42001a7cfc79f000d3e763ce80069f371e6c0034f998f32001a7cbc77900053e563bb80029f271dd40014f918ee2002a7c7c76f00153e363b6800a9f17187c0034f898c3a001a7c3c61b000d3e1630c80069f07185c0034f818c2a001a7bfc613000d3df630880069ef7183c0034f798c1a001a7bbc5e700053dd62f280029ee7178c0014f718bc2000a7b7c55f000d3db62ae80069ed7156c0034f698ab2001a7b3c557000d3d962aa80069ec7154c0034f618aa2001a7afc54f000d3d762a680069eb714640014f598a2e000a7abc51500053d5628980029ea714440014f518a1a001a7a7c50b000d3d3628480069e97141c0034f498a0a001a7a3c503000d3d1628080069e8713fc0034f4189fa001a79fc4fb000d3cf626780029e7713340014f398996000a79bc4c900053cd626380029e6713140014f31800e130c0024f2f800e13040024f2d800e12fc0024f2b800e12f40024f29800e12ec0024f27800e12e40024f25800612dc0004f23800612d40004f21800612cc0004f1f800612c40004f1d800612bc0004f1b800612b40004f19801212ac0054f17801212a40054f158012129c0054f13801212940054f118012128c0054f0f801212840054f0d8012127c0054f0b801212740054f098012126c0054f07892a0022782c49300113c0e24580089e0312240044eff890e002277ec44300113bee22080089df30e5c0044ef7872a002277ac2cf00093bce16680049de30b2c0024eef85920012776c2c700093bae16280049dd30b0c0024ee785820012772c2bf00093b8e14d80009dc30a640004edf852e000276ec29500013b6e14980009db305840024ed782be001276ac15d00093b4e0ad80049da305640024ecf82ae0012766c15500093b2e0a980049d9304ac0004ec782520002762c12700013b0e05780049d8302b40024ebf8156001275ec0a900093aee05380049d7302940024eb78146001275ac0a100093ace04f80049d6302740024eaf80fe0002756c07d00013aae03d80009d5301e40024ea780ee0012752c07500093a8e03980049d4301c40024e9f80de001274ec06d00093a6e03580049d3301a40024e9780ce001274ac02d00013a4e01580009d2300a40004e8f804e0002746c02500013a2e0028023000d3a260028021000d3a1e002801f000d3a16002801d000d3a0e002801b000d3a060028019000d39fe0008017000539f60008015000539ee0008013000539e60008011000539de000800f000539d6000800d0005) (ReplayFast.packedGroup 6 0x3a4401989cf22de248c20490f513b241cc490891f140e3a8c746916b2186431c79a89d305d224e485b8e8f0062438c01b8fdf0c4a1d7489d8f650b8e17248a088fd0bfe45b47ea516993a245a4877516f940e3a8c746916b2186431c79a89d305d242dc04d8033139e00c401a8e9f006e3f7c7478fd722de3a3c7468e9f140e459c751916b218e274c1748939218642dc018803521c600cc4e780371fbe3f5c3a0862522761d7486f912f1eca3f548b689d921e6275429187830fae1ed47e88f711eea4532879ca071d1e0c1c1aa516f864a1d0449c89d122d20d54871916f0362437c4e88609139e18942b9911f225e193c2ce86791eca43cc7ea913d226a23fc3eb87d5133626343da8fb31ea945be86f89d122d20d5430490e3139e03fc2b48625227644bc3278f650b8e17248798fd50cf244f489a88ff0fae266c4c687b51eab27947e889ab1eaa1cd2887cfd50f06213a8b6cf351d1e3f5c73c916d204e1aec8859097221d45b61928354a2d742dc0198e911d3e3a3c74680370136281c4e780351fbe3f5c04c89d122d643d44ec90af22d243a28b5d0e322c227528b4c7650ece03fa8b0d113139e14a429190b50f0645847ea8fd10ce6188c32850e9a1d227428b0d1130a5245828b3ca0501fd45964bc916392de2a344ba51618a4642d43c18fd10bd63f528aad0e322aa2752879c9d11ee63dd436d914d21e543be4e88609132a441c87788fca1d3182487450cd9aae35a2868ce3108da38ca8a5d1111c7a393c8a590d0a1d736e47f48dbaa2bf38f48a550b79d1e3a347488031006e3a7c01a8033139e281c85b8ea31fbe3f5c86b8355013628148af89cf13aa438c3a0859b0ad61d8487590f513b24334865515f864a430a875c9d121be43ac85a8fd10c063dcc36d515d850a03fa8adc8c122b30c1c1aa51578db627428aac9cf0e82444c85a87830a52148c7e88fd50c5244ba8a9c52913a9439e3c890e6a2a3274c21d82e8a29f148c4ea514da27244f44815111a222391a8a5d1111c894526466838d13a5451e2b4859ca28b188c30290a8a28726b44dd5141931e26244f2513f88ba28cc229513d9f4a3ea43ea513b8e82159c2ce51399f323e6c3ea51378dc21b6a89ac78313a944ce1cd8406a26326bc4c78763137544be4e7864f1f021932892d125139d44b63c58fa5225723fc5518902a1b73da486d51299f0e3e0c32550dba1b63f527bccf79139d441e88389d0a24f158c28d51259f123e1432550fba1ba43ea891c1d108b1436e86d8fa70fa944164ce9104a1b73da486d5121939e19cc2f58654a23f18943a786750cd9447633a867913c9446e6f783f51be1446649d8406a22f1fec53287f8a22b074422f51138fae2a5c3ea51119c823fb4721510f8f6a20ec3be877aa21b182447e4f799ef23dec325510b8d761ae47e85109a12e25aa883c995220b182436850f7907243da881c72d151a1cca880c803123e1f6287fc6b70d6a3f4287ece071246382287dc7410ace166a87cca4706ad3d6e7ad8fd0a19b27444e787410eb627443588607132a180486686d6a16f1d0485b50f7906e3f4287ac92313ae0e8420450f39ed63e0c7ea50f18cca2a0433350eb8b32437c7b58f83212a43aa877c6b7212d43b6400880313c943ae7ea87830fa9439e3d7878121ce1f5a874c9d1132a24d436886b70d6a425c7e8879111f9439e491877b20e61022872c59b14e21662871c8ad11360d62870cf6d1fa9437e4e7864d1502192a7d1cf6d212a3f547d187d4a15f248c8578a51081143564ec81d121a9437645389d4a1b73e8c7ea50d993a61fcc54b87f0a1af1d0485850af924642bc4eb5089a112275286ac46508b5434e84b902ea1a339647268e611cae397c83650cf8eba1cb2866d0b106b222b44ea859b0b3215ac7b58fd1212a1ebc3c087dca197274435889950da1432641d8fd0a18f274c8618a4105d143164e9893905d1430e17689d2a1831ac44ec50bf9fda123285ec14313ad42ee1d083a7205e276285cc45713b142de85880ff06b2159c456859aa16b1ebc859c7810fad42c644d85730b3542be1cd840ca15b275c1e383cf1da60fc47e950ab939e137c33b8654a1533f6c35485ef0bd1429e4c0896ca14b27440a38232a1471a343499086a1431814332509f8c46421284ecff1135a24c44c789baa1371fd454987f8a13327644b98aa112dd425e46e88df1fa1425640287ff1fa9424e4c989d8a1230e7422f508f915e22ec4f2508790ca421a846c89711222792845c313062a3f3a844d06f1096421e4348fd4a10b181446f85e8a10719bc53e8668a10304240858fd2a0ff28dc364507d88f6114a83dc821104a3f4283cc45320ef0c3c1868fcea0eb27441198a25045d41ce1d389d6a0e31fdc4e9506f93aa211c7d1884aa0db398c7394ff99ff2333a835cff9199941a67fc8ccaa0cf3fe466450659ff2331a802d00517c1418e8028bdea0c340145ee505fa00a2f6a82ed00517b13fee7fd8bd2a0b73fec5e850599ff62f3a82bcffb179941567fd8bca9fff3ffc5d950539ffe2ec2828cfff175d413e7ff8baca09b3ffc5d5504ba02a2e8a824d001169d411e8008b4ca08b40045a55043a0022d22820d00f168140fe8068b2aa07b40345945007a00e2c6281dd007162d40268048b0a9ffb40245844f3395f63ccc7fe8aeca073)) (q (ReplayFast.packedGroup 6 0x454e71c84831c7545863a09160a2ef38c4719898313a944663368a610cd5461e3ab86b10e5d3d563a0872aa2c318942b3875d2205455637989e4a1f71e2c895909f921624444f2516ba1ee25aa748c033139e00d40188e9f1d4600dc7ef8e911d1a3a3c7eb916b0702040c84f89d921ea1d0487d915521c645844ea5155a18e4554312912ea2ab438c4e789d90e8243ec8aa90f521be3f547aa918721c627643be87d70f6a0c1c1aa51879fa2148c4ea51558a5227528b8c52913a9427e7478e8d1d3e45ac1c081030066273c01a80311d4600dc7ef8e91213e43d43a0875d22e2431c27b915513a20eb48c385fd223219cc8bb8666a2e33a3474880371d4600cc1c089cf213e43d43a0917113a6430c1748f351272454c2ff9124a2a73a3c7468e911fbe00c401b8ea31d3e00d4019916b0702273c84f90f50e82040c87d917113a60ba449c90c31e6a438c86d91531faa44f48958609085a27448c9852313a9464e748909f1fae00cc4e790f5212e464a892d125225545c67478e911d1a3a7c8b583810206427c7eb8fdf006200dc01a8033139e43d43a09155230e45d48b8509f9d1a0e047518e91213e431c81f91190736275a81fce8d1d460e0484f90c71d1e3a4401989cf1d3e45ac08184f7207e27443b290af0ce617f4333843522da275a857ce91006200cc4e78e8f1d1a3f7c01b8ea3006a0e0474f916b0206427c86390af0e82461a862d0950fb1427e1c08ea31d1a427c49a90c4a13f3f5c81f8e8f1d1a3a7c8b58381020645d484b89d10c1226543b28033139e3a8c7ef8e7711fa241479a8f9f218643a43c885371fa243fc7ea85eb213d410617489d2a07f3a341c08033006e273c751874122aa274c86190c705d224e479a903f0ce617fc8958f850c4a195281fc3811d463a348aa90c3218e274c17489391a3e00c401b8e8f1d3e45ac081803521c63a4401989cf0e8238947508c1917e22f8c5c8904b1ffe2d4c57a8f332012401c81f904120922d845b48b751fea2c9c59e904716ba2dc45c58b9f20a62f147fd900517de300c573903915f23ff481d8b25167241145ac8b6d170e2e6c8288bc320b6418c5f68bff182e30ac5988b3520862d5c5b58b83172e413c5df905920c22fac5fd8c15184e31046848d331d0a33bc7ef843b180e303c6118c3d18aa3e4c48f8921124637f44eb8dd1081210dc83991531faa45bc3ae8dc71cb639547098f3520323784871874121ca43f486890e3231a44ea868ce3b11fa241c30586091f4a24447d58c5918d244ec2e38a710b9232dc4f291431b02334c62c90030e82368c6d68e4919fa36441aa830b06460c9c4ea8d591a9635b4296884f1886260c8688c4f18ca32048a790eb216e310c6548c990c4a440c1258251040a30bc11f8c3918de312c63d8c612295453e11486250396440a7c9c0331d3e3a3c7468031006e45ac7ef80350702040c8aa89d31d460ba47eb89cf0e82438c87291531faa436c216919321c61d0487290970a4627528a1c8c32285463e60f8c34a30731b411f8c6ea32700d401989cf1d1a3a8c1c09155218e274c1748939006e3a3c01890e3227a464c8618f35120e3a443a090df1eaa3a7c8b581031fae43948c1918f1f261df44ea897d109d463e7e8852313a9460e8c69182a32719e44088948a307273c871913aa2a7454c8725155806200dc7478e8d1d3e45ac1c08103006a438c7488033139e1d048728fdf1fae4554857916113a945567478e8d1d3e45ac1c0810309ee00cc4e7893522aa19cc2ff91830c4a19aa8aac033139e00d47eb8e8f1d223f7c018803707023a3474f916b02064554491840920e6102c490891f126a13dc3a0919321c644ec21d85c70b8617248c68fd50f16241c86c8911231d464e8c9875d2321464e49a8031006e3a3c7468e9f22d60e04081803521c643947ef8fd723261ebc8a78fd0a327464c873859ca327170c8c68fd5212a1e2c3ee8fa5120d439e7478e8d1d3e45ac1c08103006a438c01989cf006e3a447eb8e790ad2158c1aa8fd10616439c4ea51918c4642828c7c8cb13c9455687189cf0e824554872518d8b8e17248a050f39182223a8b8c9d10c0245c4879518b8c0e43ca8c4c7811099461e87190e52226454c4ea91858f063f528c1c289020d46063128732a2ff0eb42198406a29b213c4ea4f558c0a3dd47aa914ca2fb24e48b6517b874243528bcc795126a43628bbc3ad086a101a7c9cf931f2a1f5a7d1d0db1f4616628bac9d10eca14f435b9106a2e7273c33986230bd619428b8c9cf0e8244927aac93922da275a7d9c469040d44d61ff89e29ee327444ca86010da21b6429e8f8b21e7265484b90ef92022a4c4825129a252273a7bcc9d1139e3de489486d8a2871da48a1516d880e29342055133886644ca85bce1b1fd638728a5cc77192a32446528ca3196632c46608cbf1ff241ac66f8cdd19da33ac67d8cf91a0e341468c8d151a5e34ac6a28d411aae35546b48d651af635dc6c68d891b3a36646d58da91b6e36d46e18dc11b9e37346ee8dd91bd6379c6fc8df51c0638047078e0d1c32385c7118e211c5a38a471b8e351c7e452a8b4c79311f945be6f78df1122e24647ea516b8066273c74f8ea31d223a347478fd7140e026c8b589d32186431c17489391e6a45bc87a89d922d200cc4e787411d1e3a3474f8a0722ce) (q (ReplayFast.packedGroup 6 0x43f62b590fca2873fc48a15179a2f2274a8a4d14922b5449e7ec9126a1770e6c85d51319fe244c280ed01d139d42167ed9084a5f70ce4521833aa5f3167453485a2a5ef275c7768ef307954bd64e781911436064a979c52b1fc21bf443b8560a2cf459c081514591be451288bd11713a54bc67f080b0a5df116c4ec52ed88a62762975c45d13b14ba636c89d0a5cf1b544e852e58dae2742971c6d313a13f9e7f38772a5c319544e752df9fba1dea96ecfeb12913fb67f689a4a5b73f943d652d98fe2274a7f7cfef092d4b5e7f08560a5ab21344ea52d39092275284ec8bf21394b467ee829ca59f026c4e68544a59b026c4e68546a597212c4ea52c99fbe143a963cfe911b5426e84d89d2a58b1fec4e952c38fe6274a960c7f513a54afe1e389d6a57b3f6c09652bb9fd20e6295ccfe30c414ade7ec8080a56b3f5c01752b3879e275a958c3c513ad4abe1e589d6a55b0f244eb52ab879a275a954cfe302c54a9e0cb89cea54b06444e752a3831a273a950c193139d4a7e0ca89cea53b3f6c2f4529b845a274294cc22f13a14a5e11589d0a52b3f9c148529384622742948c651139d4a3e32989cea51b19344e7528b9fde26e2944c2ef13a54a1e17389d2a50b25bc4ec528392e62762940cff1137549fe4b589d8a4fb25d44ec527b92e2276293cc96d13b149de22a89d8a0173f6428d50079fe2126290ece8d1d2e4812927c04309ca273a828d051249e2e6c8098b9117262e742e58b7d17022db490e8b530aea2d52927d24f200e2df4805924f24ee48745b78b57208648247fa903b1ffa486481c8ae513f22b9a805cb6916da402c90e527796a602ec5aa5275839649ce1408258a4e31cac542872ea4df1d0481f526d831e273a935c9d9132a1ac48e75269819203147e752678e7e14b42cf526586de22541ac526389c244ea930c9b306a9497e144805901f5497660c867b1835496e1d28fcea4b33f5c3d984f509a1495e3399022a4ab420c8ed86771fa9494e437887713c9486690c8af8a00f401c5c25177a2ee38da928d1771c69493e8038b869feb3fd45925209a4122cd2926c16d02e64092925c9d101320a249065249840a288410452479a660be469a524598da1b9c63752439afe21ac6c0524198da1bb4637523f9d323f4a91ec68903863f5491dcfe51fa548e66548761194d48de63d8c7d18da31bc6308a3918b148d669988071a6948ce43889e4a4631b444e8522f86aa283c1af522d8eba1ca2915c57f0e5148a621e893713a547e684a91f91fa9489e0658258a44b053c3aa89d0a44725fc4bd89e4a443219c43189e4a43f275c15283f107953cce4b8904b9046275280bc43b02d6104a808c1eb03d23f3a89fd13f13b140063048664a01f42f48ca500d9e8e3d3c3ea501590d62752823c2eb13a541267eb84d09fff274430086e10da93fee41588271fa1401607f8a0702093fde69983031a69486e90d8ff7200a3fec8298bc51ffe41248239015201a403c8008ba317222e945a99011202e2d545c985851645405e5948b41202e2d4c5c880f31661405e5a78b3b169a2d8c5ba90171711411e8238b5d2096404c5b85049a096404c8248b75171640545d24ff7a41e2fba90dcc051806486c5f88ff717e5486e8298bc120b6418c804d20f17d9414e8299009200e2e2c90d904916ed40265d09007170a2df45cf8b9314322e42803d21b16e62dc4808921da08a2d6290dd045208e2d7a822d04524364874803900924323cca90ecff5164d486e9048b36a4332bd48a78af6a42f32d47f38cb6a42b33bc7f28cf0a42736bc1c88daca393275c703841f1c1145de8bb8e33239238c28bbd17713b140f67298fef1ca9484672d8ff11cb941268238b63209248248078b3ea08f411c9088ff5207948469048b3aa41f2f8c9078be30c5a2f92907c9cf02ea2f92906c22913a1482e4e886090eaa1b62904cb3101362cca903cb911726176c2ea8fd4a40b138c4e38046a407274430487552195480626a859aa3ff3f847e951fd85660a728fdc5ff0cd547e63c187dea3ef229444f89e4a3eb1b8c3709094a3e73f748f951ed901247b28f9c2a1053947c648b8906a2e30dac8b8859ea3df37bc1fc8df0a3db202c7ea51eb905e148c28d51e98b4e167a8f3c60b01361b3c11451e58a523f644178531224d478e33491db23c33d447ea51df93aa477454e884ca3bb21144ea51db8cca3dec33451d98eca180c33251d793a246848eac0911fa5474e6bf8d8110f227528e8c1c30319473e4ec896b153a25ca812c3052049473611989d0a39710cc20851c988ce275a8e3c45913b1471619a8ee90671470e32789cea383016c17351bf8b8a3f528dec0cb07060d628ddc1cd039e3f3a8dcc0cb06b146de3a2826f139d46d6211816d081146ce11c813b041146c60a78228a35f073c04051ad93ae10741d183c6a3570fc41f98fd2a3530ed41d98fcea34f105c21089e2a34b204c40e8fd4a347211c4ea51a1845208bc766919f84763f4a8cec9350cc9466e2e989e4a33321d443d8fd4a32f1a0c4f251958406280410350e793ae0fcc09e83cca29722c445f89e4a29f018427c89d2a22b11ec88a5073a0e61022868c5dd0bbe279287ec5230b353e4e34a869313c942be7658fd2a19320f4864503f8c521ae439551938f6a3f42892c9d122ea18244ca909711f9) (ReplayFast.packedGroup 6 0x27929ded3bd13a14ffe39e9180a7fb4bb423d89d0a7f702f405f8fcea7f348a420553f7a536288c94c53f59fa24f5c82453f38c024ba29f8c73d27df189439a53eda452102a952c9cf254a287495353eb8d764f249e3910aa7d306040c19024a7cf4c6c9ea53e593b211ec89f538ba12a1bbc9c553e38c6605c439451e98a4647a489353e18e522a0c39753df8a6e170c2e053dd926a40029edc4d7209146de8db825f0e5d4f664e88239028e4eaa9ebc6310c5e3f429eac63308114f4e0b68fcea7a30e0405c8360a79f24bc33c8668a79b09fc12c53cba5b24b047cd91e2a79318ac3148fd0a78f136482451af861202f48d75397a4d24e5a9e2c5290b86167a89bc9d10c0244da9e1cfd5212a1e2c96253c182f605ac4e7873d0c5a1cca9dfc41b27514ef629b93bb8dc64ee68ab8a7f25c94ede23d848324fd4ed613080c1039609629d9cfcf23764c429d8c53126194ebe0bd816b139e18b47aa53ad8736275a9d5c9d12526282c8e653a9881228ac208525b8746496a9d3c039017e05a495a53a5827a4a7a9d1c1e703ca3f3a9d0c14b25794e7e9518a2724d94e76953939b836a06e47e9539981964e5e1c08360a35f025c04291aea72b273c01f81b925414e4e4e7826b026a49b29c8d0730836275a9c7c57720154e3645489d4a71743b43749094a713362c6b98d591ac14e1e151938593aa22548d153838c4a1cf439853818c62160c394537f8c9218dc39851cb88360e6c8e5537d9ba6378a7facdc91b4a3fd29bdcd831b254de66ae8d74a6ef35746b753759a72353a9b9d2391a454dc66868d22a42b34346945217a42e485298fcc73190d4c9e6398c8ca0cf4c7462e5065988e3172830cc4718c541368268c34a41f483c608532597ee3042996d20f18154cbe5fb8c0aa6574cac9978d70a6574cac9968d5ea6574ca49958d50a65340649948d3aa03348e480c8d24a47348e4992906120ca336291cd2391a1d4c969929067264e327a992d323264a3222991d321264631d2990d31d2642317a98ed31d263e312298ed04d263a30da826d055209a308282ad20f20aa3032907d05d241e2fe29b7cfd700b600ba9b6c391119d48f634081bf2479462e7908f1d23154dae3b585f6a6d3268448e53679342152a9b2c9b50be945de1c98064a07b121415451c989220722822c48f0091414e8299044a413414c5c0920923922e6282ed05320ba40f45c150b7a16e45da999d0b72665484e9099332a6c737b46fd53619bd637ea9afcded1bf14d766f58df8a6b7373c6ef53599b9e37729abcd9d1ff94d566be8d8ea6a735ec6c753519afa36329a7cd7b1b194d366ab8d6aa69734bc6a253499a6235129a3cd311a8d4d168278d189ff3324c7fc5343992a3fe29a0cc6b18fd4cfe6348c7ea67b31ac640533b987e314a90dd21b18594ce690d8c2aa08b2e0482e5053a0a641145ad505396ae2dba836ce4b20d94146724906ca0b7392c72750639c92393a99bd3371829402699b8c12a4374cdc90d8c16a0bf417c5fd5337a66e4024831905b20a2414c5e15337a0be300299ad05f17f941b6726906ca22338fc88851779c5e45da999ce2d22ed49467159250a66338a492850b79c0a42da909ce03216d48667009218a07337fc81c4ffd9b563ff281dcda9207543ae6d390eb242636ca875d0eb1b7d4cbe6ad932d9a9a4cae69b93299a42406691c8d0aa09f337c827505799ba415a82cccdb20b1485666b9060a473419491c921519aa40646725215a42a33ca91cccfd19fd3fe66528ff8a0d7328c8355069994241a290bcc9d20cd41969939065242e326c91c8caaa42f485c65c5327990a4c96638932398b64c86622931f98664c7660e904d981241569078bf4a0bb2e5c904520fa392483c82e905517722e54826520fa41e2f9a8e4cb7f207b2d5c5b5504395ce410a908cae5208541b68369211207a3962908d2111cc141b683691c9207a395a8e4d2111cbd42de85b8e192392383a85bd0b71c45486690c8e172392383290cd0b71c4140e681c8e152392382a81cd0b71c3d3ff67fe92131b6d3ff68758dc2a07740ec9098db4a07743ac6e04ff59fea484c6d84ff5a1d636f2827d04f1fea40646764ff5a42a33ea827ccfd1a0d415e82b904f203233aa827d21519f1415e67e8d04a0b3416482b901919d1415e90a8cf6a0b333f46815061a0c2416480c8ce6a0b3485467a506199fa34027fccff920c248e46595061a42e3302835d06b20c248e46585061a42e32fa834d06920c248e46575061a42e32f2833d06720c248e46565061a42e32ea82fd05f20c241445de9058a0bf483c5f55209a412417c82b904f177548269078be8a087410c9048ff520763ff481c9218a6370e9c4eb53199c2248a4709531793a642547ea87dd1f3241c280dcfdf0d12406c275850ea62b219c4319197210d3cce232846d1e6546868d089d0a0f3276423b9078a627276423d9078a6233f6c0bc814b02594c3e12f8141040d48ce6bf8d8123a648ca8f8c78b23e14c367ec851f0a3547ee33991faa6170c2c1c08354a6133f640428080a4571d749155307870e21f41ad51fd9fba47f28b8c36922e14c167ec80b301260202981c9b3245547ae7ec91eaa6033f642b191eaa5ff032c0ef82810302096297ec9cf007e47428adcfd9012e02028d7cfd9235d3fa67f4886f11b5)))) (q (q (ReplayFast.packedGroup 6 0x5596086810f13c5558e20d89d6a7e31d749f85561854a4ac2aafcebf1d7207fa884c9d9132a4422a56c465295955762bd862b2ab713cc9e350cf8afe433aaaccfe31fa9555e06585750e6548e645188ab13c953564ea898129a94cd6aa594f725bd511e4e9892f100651c2a69c9d529a64b4aa52c573136649c298cc9d726325292a7dc5670e6551a698c946929f6350c6aa8d3d288d50fe98c943ea6af51a49ab4ff5a9f651a47fa5039a63240e2875d46921d548469089334a42f519c90b5043a422519c82192391a514166a339058a647484482193231919415ea339056a68b519c9a25009a422402282fd21120bd483e8219211241d4cde9089336a0334844a33904320314dce821921128ce4dca833d2112086419a990d21120864c82995d04328ce48449955329a0864844a3393291a9d4cb682192112659555682192112646321a826d2112086413282ad2112086415282ed21120864172829d2112086414a98ed21120864c74631533ba6724cea909d319242542de98c90b6a4334c6490c535ba9f64d6a9acd4fb26b140eea34903a9ffb51a46cf8ffcaaa753ec6e55551a9f63732aa7c56b0ade3f42aa6c8ab2515552e3c289d4aa9311f42188385051a401aaa3c14f257955167e79025056a0cd2750d26d1d424a7aaa1c62d02e2273aaa0c9d51fa254bc3c091a2aa7f06040c18fceaa7b273c214926d00820114872553ba30631eaa9cc37d06a954de1c5810101fe025402d8fceaa6b273c131817124d954ce3c89478aa634b4c54792caaa5f20b44178fd0aa5b02e4080552b887605f4203552993a613dc49a92d8aa4f31b41248c6eaa4b0d0c1a589e2aa471ac44e8512393b211ec891552193a2265430492e8aa3f2e4c2e58b90aa3b27442408151252d546e35891870eae2a0c39455198e924a32a8bd0432422415492e918eaa2b108c0b8951388122944205551185e60bd44f1550f8f76543645c888eaa171e1480191a2aa1302248d15507810e08ec1045505828201042148198aa071cb4398857b221554069238d271a123442a7ccd3d1a7e491c6849370a6674c646f494a326c64ccc90c91112662457ca7c521ba5c62a1c91850138eae1abc80954f78f5e1ecc7e854ff86d243e687c8358a673484499c94ff180e53f4a7b921aa9ff402490d54fda9362fc2a7dcdc52636371a908cbb5217a2eda821d04309c64842a33d46713a953e6728906ca9ef417c99b5421a8422752a7ac5790a7a402aa79c0b702de537aa78c1710866104aa77c57d09e24f1aa76d25d17e553ae4e78039083a53a60a0926ca9cf21ec8ee54e580a23a4495a53a5836a4e92a71c37506c153864e9907123b642527cfcf9f1209537e02d94dd80724ad2a6dc5ef25195366533859ca9af171c2e489e4a9ab27543c2852d2345534e534914c9f433e9c7d092d2a9a33a4402792b4a99f1f743ef84e3299649b2893c53d224d53363ca8908a997107c4eb54c98fb23e843eb54c780764ad27a7cf4f1e961662a62c6730bfe199aa61cf7d0ccd3e7e7cf88fca98311bc230845ea97f05c4a5ec41d081152ee1be922ea97319cc2fe866ea96f3b5c7e954b58ce617f4814545fa12a517aa23cd531ace35dca2354b3883a275aa58c9d1132a4fcaa2ed45d0fbd51be402946ea95f0bfc7e954ad88f2117a80ec9cf0ce617c480e8a5f25c152ae20a89e2a95319cc7ea54a78cea19a2a52cde926c650fca51cdf51bee446c6f08de4a9431dfc96f520998da1bc463750138a7a48c2829d05320264822a4fcd111a4d527660c86911835526e60c81bd183552666bf834f1b014c5698a9497a58e2792a4ac5ff120a3e2433654939baa3792a48c09901f5523e4ea8785138e0a9aa46d06320a1518e800860928c5522e60c8689183552266218c4aa90f27442fe92e91f0e19b2a42c1410401520e232845ea9030e0408191c521013dae7b586eb21da3fa44f2547f98da1bd463751999afe46646c0547d9ec63d749654f679ede3d9c965547b82824aaa972d2e51efa48c27b4d14d1ed2468aa3cc78125bd51de13b8287287951d60ea81d71f9d51cea3789cf083a275aa38c9d325822a44838546f89be248ca1a546d8bde3f42a35cc190d02306aa34cda1271a368aa33ccd10f0a334aa1ec3ef287951962f5929ca8c73d0c3365447a6aa4e249ab8d9926b240eca23546181360cd2a2fcfd523f21e0ca2eca5f0fb94fce4e886e127e5516e94e8fd0a8b33f54843878910c1515e31689cea8ab0a1407d54539aee3622a28cf511e8a19baa27cd891b31513621984109df73bec4f1544ba51a3d24947544994f2470aa23d35d1b9a50fca22cdd92887379c6fa5441870648baa1fd21324324444998906322be4142a1ec3ed13c550ee3718fd4a873188c3138fd0a86f312c63054358fb22a3c3ed54338a4a402aa09c435282550c627b9178a85f13647e8542d8a42402aa15c4d3209150a64e885fd0dc24ba2a13cf8b1efe4ba2a12c7d71e961f7a887c9d52112421c295910ea84713742e285a0a843421c7ea878325a9507e0b8941d883a1022a0dc41d202d506629f900aa82f229c27094158a5a1d242cd541382f6101aa08c17b0876101aa07c42d082a1042a06c9d10c12150c4ce9230a8171d049f7540988da275aa03c60b11f950164e8848102a2492aa01c0cb050203eaa00c80f101a) (ReplayFast.packedGroup 6 0x3b3490655afab5e4222b5dc6b12d055ae62789660ad6f0a0490656b58846273aaccc9b32b315ace11e823713c55ac60469608ad5f14d4986504793a64a244ff9046ad5b1aa43558fd0ad5734cc8d28d34ad5317c4370867325715a9e4e9843f00be4a1ab52c60725395a8e185927ead43597452d93c4ad3f02641c08334ad3b1e0c43692d49fd3174c7f4569b89ba1662b4cc5d10bae45ba99bcc992b3a325a9add35b266e5a5c6075337a66e309ab4bcc19183628bc60356959a960c2c6a4558d9bde56346f856938ade4f6ab48c25f019605c493a568f9e9a3f52b46d229080d551e0e683af2a8d5a2e51881fead13273c927826b254d5a1e914843312095a161b0836d06ca278ab41c7550c661ca2b40c7b7285551361d6944cacff05cca6f517ba2f62762b3ec5770af63f42b3dc9d300be0e0c9435607837606dc4f14ebf8a46402a75cceb91d7e581c978567982f60962b3bc3811d3159d66fa96739aee379c6c4962b2b6559c65f99325139e308c612949b180e4cbab37c99b25014b7e3c08ffb25bd59b64e889950d3e4fcca1d92e8acd713dcb3053cd83964f32b34c5670e69599eb0196659b0a361c9218d6d26ed598e1b389e2acc31d94800565f818253fab2ec5290b861682b2dcc6d048e31ba99ec9d908ca4bba9a0d341267a31b46378c6518b228e462b5659912a20a44474f658b3a3d942cd565784c2076412c504f9cf239fc81282b306fa0cd282cc3052a715546699881b1a69536ea6e89cf1fae4ad47e8924f29b53dae3798f6aa47f40941c091c5247d4d5e9ab95509ffb3ff4aa853599ffa4d62834d06920b140268048c26a6b74cdc6145551aaa24d6aa33d5511bb543ae8758d831b2d415e82b9467209e346ab2ad0571a2d554e82b8d14a1d743acaa9503b9b3640eab13c0cd2c4d594e4ea91990d0e1a0c919559d84de1d2c4e750c7a18e56729e1d3c313a5576e79095daaca30e944eb564f84c203040bd93cc9d9306a4764557f850a55faa7dc75d29f553be31394eea74b4e944e7550584d65412a6fc0b529bd54ce3d79532a7fb1a944ec86a70d324ff2b26c6a30a4a4e3ab25d2290821583602c960ca83320d4a0c55bf89b256faac6c4032b1954c6a9889d4ac930784066830922b5404e80989d0ac8f0e7c18282b523e5591635085ef0c524a72b21c6a30a6214749c75325a4224c92b20c08d0201573634e95ccac3b58744e8521ba4362742b1fc99324f958f64c0927aac7727648d492769e0f10242038f070856278ab1cc4dd0fb958de8d492d0ac6b07fcb19c141139d58c62b987550d62502ab17c41b081158b67eb8fd0ac57366481d562989ee1992b13c0cf1f9d58964c09284ac47208c4ec56219f3e3f52b0fc6770cd558761409074ac37016c08156199e9a3d04337561787520eac7e755cd8a4a5732b0ac38306c1584e06180c71f9d584608089fd0205583e9ab9358ac1b02d40b494dcac174154826918f2936301ab04c10113fe0412b03ceb11d6a0812b02cd852c07554c6ca90eaac031d04af855ffabf21ca2afec32b1ad94fde9fb89d09d7f3af476182049d733ae475f8204abf7167c52d85a0a95319dca5455f98d5e1ab47e855f79f123f52afacb93022e2e42af9d1bf0b8157c63968a8b0e55513ea27903aabdf48d44e94ff59a66291469a537ba6f63fd2af6c3211ad957ae31287550e61464e3db9192abd337446ea52ef93b249dc52492eeabcf274c46092c189ee4b02af2c8c12bc7226444755e1939e4a9c4fd929eabbf1ca45398730abbb0a0408055dba0f650ca75dc2011d76081aaecc9d118ae4914aebcc6118ed54664e784e12a31511690c9551288957566fa9218aba700f40dc8198a33f08e48cf55d18bfe24d43338a850cd5573e33985fd0cd9441688289d0ab9b20d42a0900aa48331b463792410dee2792ae5c9b31fa2442c2c087289d933b247498184a9571064a55523798fa48dc62b8c60a8a31f64a6494511fa957264e99047147e4102ae3c9d1050208f423980992531571627a86272b87135482455c1a41251fc7ea55bf8c4e4962adec89b09c216728d8c9d1090246c2addc0c32b6d44d66f78df123de44d2adcc34d217d56de04a92b6ab6b02cc05a8fceab1b10047e989172b1956ceaa88dd8ab6303bc0758200ab5f14a47ea55ad8b0616047e855aba0064e12ad4c0fb141a03f2ad3c67b210542be94f8ea1215d3d569e48f54ab373c7c78d959aab4b241c53e8900ab47026419c55a180aa459aa3ec9d528fa4c32acfc73f0a5a166aacac9cf08465652aced041218648a479a88fcab371cf49e4872aab331ac44ca8976ab2f3f7c1a48fd2ab2b0104936559390ea3f528c4c9d5112a4622ac8c09b0132480aac7c139040156367ef8fd4ab17026c9014f7d9efa19aaac4c79325bd561e21d89d2ab0b22e48bc529393a24a4c502929aab0709ac100558184e60802abdc7610eaa55ec4e8557f8ec20a24a9193e0aafb24d4817557b81324832abcc10d2529435e27090d6a7031d549c055778eaa4e0aabac09901f93d6e2c190c89f2b55bc74c91c51fa53cee79d8f951eb555ce4e992351a7950963ef94251f4e3f52a0cc579283155c64ca927eaadf04240478100a94f1d4ca53556d93b2078c83e556b9832306c0df81c31fa555a61c5956781320cd28dfc5c3237d3b461008ed10409)) (q (ReplayFast.packedGroup 6 0x582aa61cf8729855fe68128354aa730c2c4149538afef41bc7b38fd4afeb229caa057c3abf61684271926caf935f247ea4e919d225f0abf9d37326e95fc67a08598afdf243c48a89e4afdb17b47ea57eb9f563e7448157e993a641c453192c4afcf13d433253db89e64f6abf2c9171fa95f8ea318fd4afc3427c96d515f9e92199a998d33122bd5f7e84f91bea087502495f560ba8124afa9bdc30729754c6629694172f9649b28dcc38123715d8eace825f0e5540ce8a79032af1f5e3cbb15153a2a64c62b4ad1532d2a4deaba2d78f2e8a582a999d153266551a6b4a915328d1545ebc797452a2d50fe8a9943ea6eb5a549ba5337af1e5d1499b9042a6475d14bc79322a69b5a549a650cdad2a4332907d745241d4dceba2978f26e5419eba2978f20cd4c86ba2978f26414caeb4a978f2e8a4cdc995532dae8a4cb2aaad7452f1e5552826d7452f1e413282ad74520a9414eba29052a31f5e3c8c7531daf1e5d1498e533baf1e4cea99cd78f267230fc62a5111a2a644428afd15322bd5f76b4a8d52afb75e3c61d57d9af1e30e2bebd6951aa95f5608f9662afa7453c8b357d1a812119493c57cf84ce06dc94f57cd89ae4962be5c8a709c6166abe4c9d30f164f0c5319070af8f2764230846f25d55f163ca8906af87013495a57c193b24bac51a9276af7f0e0c1aa57bd86ae5eee509835eaf730e0c06583549f1717fc7c59720a8771b84a1d57b7811a03f2bdac13725794dbe01d80c926dd5ece01d96f8af63050423292beaf5f09ec0899640af5b051495e5329a4d20d5277fc38122b13bee9578efb257e3bfc9575019af1e5a54ba2901926ea5e749944ed5a306315aaf0c9cf0276578476a8206af575ccc9ff57a993b244fc0ed9076af4f31e46219064a64f4c9c83457a5885249b2bd1c389200d5e8609792bcaf3f2764414963caf3b34747fa8d1ea2a7454c71c899f1c75454e8a989d0a46f319c91b579ba12a46944e98433056e0df494457998b3e29742d157978492091c7e9579583b24cf2bc9c13727415e464ea87832e755e3e617978b18615e3621193a8aa77274462c8c652a755e2e35981d313a15e2698d93d4af0f2764183847b2e694bb6359933cae6b2764b9a92eca5674acc51092aeaf0b182c9d55783823a03f2bc0d19f24915dfe7528fd2aefb0a8493455038eba540abbdc47b2e6d5de632b86591f3d5ddeadf910aaeeb496c2045773ab66379abb8c7b90f763f429e9c17327a55dbe98f9216aedb54444f1842d251157162b887bb2b895dae27a9070aed305147e957678f1641c2bb2c33b14160cf27cdcf9b1f525692bb1d74524ba273cab595f52c155d86140817104c602dc12c575f82825d62baec3a108ca51eabadcf9d1f565692bacc26b2a0d5d5e0d3929eaeab0e0c05c8358aea70e0cba8c0b906b95d3e1d093beae5715ccb95574d862e0d52988c13926215d2e3d8941113a55d261d29268ae8f226c456835ea39b467c8e6505da0ba5d165a9857516a95d0e6268c612bed5d067cc8fa52b495cfe27b88c70ff95ade04c96b6ae7b554c695573b93aa229c29691dca8f7275c20e947aae7302e41ad573787420c1ca415735949e471ab99c6a10d463f42a8fc3a126794b4e4ea91dd15364b4a82ed05d20a6547c5be573193aa0d641aa88a906164532b97c3a1283d5cb64ea889522995cae3a0872ca9df1edca7757298a862182b93c1712e4b108c20557238f7a1f042cd572192062a54482571f82f205f4845571d86ee5c6e1b28358ae3305cc0b6908aa81b27443b2940cae2f275c152921f14424acab31c3632cc555661a488752ab15c564e7803d1d364a8ab89d24f00821f72ab3c4812acd55a615b84812ad15c4639f9270ae1f1a94938570da33e081ab85d06918ee322ab84cea51d3603f2b83c6810ccd5c164ea852d2e0141a699b9068a42f4cdc90b506ba66e41aa9a1d33726853fe699b8ff8a0334cdc80c5373a66e4dca994d33726515c06b8089d4ae07275480197019302468aaf2c5692bc95bfe2b4889b111d5566aac8fd2adfb02dc0888100adf70ab49685319a8ce4c646e88dd4adf3032402c92b49f0317e494e8f810ce15bde04c95dcadeb0e6cb79c41d08195bc610f821524913b367668fd2addf097c9e656ed932a181c7cf56eba9961074a6496e989c2273ab73c8a709c2166ab72c9d91302208c94256e3887645b2853c9d91052429ab70c9d9136620cc93f56df83ba0c3c04a9308adbb275c09f83f325555b6e9218d6ca91331ec91b924529115b6623d860713a15b5e4ec86b1135e264493d56d5a12a47e426f9434ada7119423b830703b2117ab68c4f12d25587e277961ea6fb17fc33e866ca073108c0b88408a51f306434b8c1aa3b713dc3ae91daabef460c63b56b58c4a5ad49ea544ba89657dc94752518d321d54abb8a7727fd52361ea8de0a6f74cdc6f0906118ee322c8348d111a4e34f46a98d611ae63614b0194671bce4d8c832931f242e4dc49ba937726f6375c6f28df7243242dc888948d22be494481c8df31ba24df2b67d4c929515b366f78df112325632a57cd331a6a3fdca57517fa89a28a48bf56cb8cde19b48a79229250d5b269708a5f251d5b1e304866cad8b3cac7979420ad8713bc33b8668ab5f56bc4ea56c19fca3f529f8c9b30d4a4fc2b5fc08701e15af64e882812532) (q (ReplayFast.packedGroup 6 0x40de85e9036b1f763ecaec586db0da2752833d067242d65461fd83fd2101653e44a950cb0d35594c3489e2b29b5594a96510593a21abc2a087552209568608595a0a6fb1d3c9be594ba4421bec4898feca60b02149825949a29e04448b3594788ca275abf7d7ef1be165162329276b2870aac9685941812603ea9b5d36b125164fe18398bcb27b1504a1952b781164adab77c1672ddd5556aaa9216af6705a4bd9593b87fa0fec7e958bfb17e37bac9cc90f1be15ede08b97b6a43727444ce8755243564de3aa86990e694a064cc9280b26b1d841408728ae8731dc993544f9af2513a8cdcdef1be224546f8916f2d32243c8cd58fbb1f65d0ac99c60b30e53d2e7a592f8b2633f948cf50698efe4b52991d32320d164be0659274b25b3aac100561788ca585c93b592b9ac635649bc59299f1223fac93c085290b1194a42592590d24b5298fd18f20c1419e8339183263d648e2788664a437182490d5921a006456ac8fd29f13ee4a82b38d6712fb14bce97990ecafbb34fcbee591d860e62aac8dc7552bbd63eec7d8c76b2330da416f52fb81364beaaf3d0952bcd645e5c9811d1721644e04c9865229e644ac8ac52b10f654c2c89c9d3066a3e5479a8fe3212a41c2c88c28504b1643e1288728af270594bc9590d8a7a5932c85c7830ffe1f72c84cb91310f047cc434ebf9d7e3f42c83d3bd27e63f52c82c98113b1640e1be9158b20329b47ff5469a46a51a2c7fcf4d1e82199ac7ecfe3295d63ee9228c58aae755cc90b51ff9bde37c48b78403080247faba8c3812ea163e614480faae6b27640f19734b1ef026414495a8abef57dc4e8573987025ce2c7ad4671bcd63ce2ba838106a955cec5a931eaf1f06cca2a58d796d22fccc6b918f1fca5e3a7a3cf470b353fd6bee8ff52ae563c669398ceb1df09dcc76d47504b163ae4eb8141084e11ac95f58e9abb2460c63b58e79afe3604c72c345069a278abd2c9cf00825e92bcad79513b160264ec84773011638e9348efeb1c3323c83558df8702032c8128354a91b52341ee92b2b1bb1a6439f872eaab30d3caac58db8eaa57e4aef58d998465f62ae0d48b2b81635e5b48bf3139e463cba2946b240d6356a3a980ab1a7118c22f58d1a47a306ac62c5253189633e69e97dcb19b0a2481658cb8a664c32c64d32f231d631e0ed81dd1f9d631634e94f4b00b229cc0258c394624a5a925c9d1039a052c92558c1af664092c5fd87b1be162f61c0926906a956de93495b6b177080c50d8204b173463c6265035a38a0cd479a9034a7ef4fdc8e2919eb16f1d74b1458b5a31e419294dd18d25f13b3e767929ab16734cc69a9551102e2792c58d5d918ee463ca93956ab15f580c6c298ad9afe3604a4c9558b1570e040658354b153344c693555990f65562c53d0652edd62966b998a39a7a5f746b058a1841e084419a589f939e10a416e926cb13b34cc17f8d34a9f353e4bee56959aee513cb4a589ba8c65882c4cd80d1fca5702c4bcc19183655ac7f0980ea8d335b46329489191e41acaa98c6118ee4d246958c8b1a8241a4beb8d11269a349ca3455d9989a5762c4acfe5240d624e01d926caf4f41a46268c8b2bb3315caec8c612f4d62466b08dd51ae658128eac33d06720abc8ea588f991641a2c46d18f189a318295bc083256d622e04b915b238a020c7e9588981325af2c43c12113c5621604c925eb10711ac4f1588185664b4298cc73f263161fe4eb8465028210a4b0b92beac435254b10587d818a025407d5443a6ba56cca21943eb043097c0ec9820b0f710042018fd2b00b4254c0258798f064b6ac3bc9d101322744b59827b252d61d63aa94b4b0e71d843aa957b13a228c404c9296b0e302e4a7f586f89de19a2c36cd631ae63564b32586b811e5842c34c27d01fd619e0d19294b0cb0264ad45863816e098493a568189ce5a02c30c6052c89617e4c3898513c961767e8985b8a7e59329bad3b11fa14dce9b9901926ea61669238d08af635ec44eb58579e06278a7f7c36d1fdd61561b689e2b0a74dc49ba58518f0256227cccf9d1f324532c27d09f10e64b6ac26c69b0d3a3f42c25c8692a615c6e1ba971aa2975fec4eb508da11a452ac1cc78d30714a063af9280b0933d342cc58478d6257aac22c78b2585449e87f9126b04f609c523981cb087262493e584182724af2b5bd6b713a15de6bbc94a8a80334cca008d34b07f136c2e292f8a9431e1ca50583d860e0da49e8583b8c064a72959d2b313ad495692b8fd509d64952c1cc91711fd60de0658efea0fb0c1c83e5835a37e4be2c12c6af304960ce2ff89192e4160c6ab29004b05f273c33b84db238560b648b92dab02f301cc0b4f479e8e167ac15c37906c60d62c14d1c52341609e456889906ad60962a08ebeb04703bc076926cb0430a14913581fab3a097c3995817a65a605abdfc5732f7d412627a9048b03b22b444c8358b0270354c09581ba9323f4cc0ccd7f06923602c0bd18f29da5d12a7ccd1f13a6344c69394f8b02b2324940581381a649b28a5d14b111d565e6bf8d812932565c8cc58118a46449abd0c1452f41539e29494e6b01f1a043448fd49efb3e1c7be5547826a551ac06cc6d2f2e31bac05c13525796026183913eb00f46fc2cf5805a86a13748fc580387025242c00cfe11fa95ffe0a492a8affb0e04bfc57fb8282) (ReplayFast.packedGroup 6 0x5f6c6bb8d892c56454cad996031bce36149b18d73287e35846fa98cf1be2349c4878d1124825c2a98cc9d9139e274483689950d62275c20e97fb136628ac0a097cf0872260498c928504d653ac98d929f31d64afc77d819d03f20dd41b2980b27f640941ad58c1a0da27444ec89d7139e1074bfd89b3145666fc9df83a51456273cc6098bcb3cf51d4b3c59e593b226ccbcf59e39a825f5acf0cd5926ed657ebb7924532bd67464e7841d33ab273c12f99d4a8d334744e98c5713a23424a34506da0da27444e786b113b2275c20e83a12f6141b64e789d7083a41b4ce8882f13b20e84bd859d1939e41b4ce8893913a21d54cf089d733c6276420e83a12f61678e4e89001220e4c6c84b895f1e6e507c39459e18c6241b4317952f13b2273c4eb841d07425ec2cefc3a128396666ccc89d2b3bb273c1359594b3b7221c4428728b3b327443049463338b48c4ce292e8b343274ca35948b3341675e4e98d1d246a614ab4ac9d31a3a48d49a58d2b1a825f5c9a7960f2d29441e4e889950c12441ca909463338b3d84ce259d582824a7ace9d47f2a4e6342a30ca770e616746ce8906d28c20c5c23b8a51227d6746836946113a21d544b4882f105a258c9eb95df20da51844149836b39f52bc7f096aaa8c341b44ec882313a21ac4185875507025182a9ac9cf083a0504a9a51698c624f5c84b9168b1d3310c62b89d12fb250dcc7459cdb12e4062ce3d9c72b5d672e4e98d1f248e63c2ce4d0870d0e48827ccc6b125094ade95b8fceb38f1e0ca6954e984d653a2ce1c38101720d6ace0d54f2e2141b6cda89d9139e274483686b113ae1074bfd99c10282265490587550c12432c7b09229114e670cce2931b129e237495799c70c66521c7ea8783122e3e6489559c793a218244ec89950eaa1ac490590cb1ec2273c4eb841d2ff6229cce199c5139e275c20e9072b38b24147cf94271fa9670e3aa860909ba63fca3187210e12167298cc9d913024a1498d88dd11be4afcaa781fd26316706cda89d913a2273c4eb841d2ff626ccce080b913a266d44ec89cf13ae1074bfd826b29d6670c92d830907024982ce1c9cf13ae10742045775a9fe02f405f9774b38349341c0922eaff7276435889d7132a49ac93d931b2ff566fe1d18408a8c30f9488383e328c14d365be934ca0db29444e789d7083a0f549595705914e5c127f7c46b1fdd4446888906cb37b023c081544f9ac2513acddc47b20ee117ac88d011322166e64d990f2ab33425cacc59b78e7e15cccc159b5939e275c1d0841d2f61538e1b294e2b3671a243335999a12a6662cd8c4dd31fe1662cd7d40913025f02cd6c63127ae425ca99597f93a21d5434c997ead2b5f6cb4a55a3860e568ac84d909172550c64e988c7286166ae4e98795118e54a2cd4c42332330104c8c59a789ea5a4acd2d3d30811668e79a87952d3d668684a97c8ab470e04ad1584b8a56612aa12cf69284a4532ccfc8690a3e54c2a61d4c325d13cf679c8f3d2cc13e664e886090eaa4ba49188f6123463e6429193d7290e5f8a879c57f21e540ee6c2903ab22302dcc88586db0da40eab0ac0b92c29648e3ae9922b33b5954695599b9b0e40eac7ed8fd2d5566662779070b2ff27442fe86e132fd665e3aa863109e24002a2dd3d728b559be4d888c32cdd455e5379156b01705b4c0559258a526492ccac60928c619b4cbe8fd4a69b315c4e88c43180e2fcc5b4905d265e4d32cc9cb9321a22e42aa3c16d2a8d4d36c6b9065269946968d287d4b323347c4e98d1332c6349c6849247319d663e02d92b4ab4711ecad1598da7ae3f4427a87552001662e34c943b0d91584e12f9612b313632cc0750518c123e7abe2c9932f89418e8319050b30f1a9439f94a4b30b17fc47f59838d321d543995613ac2649cacc0c523234541e623b97a920f165fe8ab8a6f28515f36c12954f2f9a3f42cbec67d0cfe2792cbdc8a709ae567a9a6d76f2412549c9a68b931722481c08e8fe5301965e639f94fab223098c0b39910b2ef414c99755c19a5662c66a097daabe7306460d946b2ad62df491e8fe509ee231c29c85670eba57cac74d8e9316231dc8c78fe52b8165d68089226b043059cc1059739a12658a767d3792ccd65c64e89971233e3b3c7e959719dea0abc19b596f9886312c83098e8b2db35e46c4596b870265a604c9610b2cf49a492f59659832070460d5963a42a633cbee92351a3e4dc2cb0c581329d657e62193212ede3b54aaa595daf5e50f2cadca6b25a96566744808d2341655e7968f272b5d60962b59824a69b2fcc4e7976f2aaa51fcc68d8d11831415e60c980f183545661be9158a24f3c8c78d9126a5bf1ed479292dea7b71ecc2b293daad3b275444f969ca6874d0c82b4ff99ff2415a9a2d3432689416e7fc9344a223444482d5063a222418abebd7d726996556beb8d66afb75f5c6b25009a0125f6a9add35b2fb541ae648906aafb33094bec5953933e120c4e8576daeda274ab65d0292d9563ce2b9830731e5485e2b998f2af7f15d4bdf5915b22a2752be7d7cf139d5d860f19760aef70744bbd56c59e625b12b69c39d2da55b4631896d0abb310744eb56eb88365baa9f8c57f27e1576e78d95daa66b3c8c7929334ac9f072cb2758c590566312a46d48d1bc15d76bae89d69fd322847f456df81665b7aaaec7b32ab9))))) (q (q (q (ReplayFast.packedGroup 6 0xdf4a8789d11dbe46bc9fd925b2482017495a80990512037c08357a388fe5e8aa87c75733d2276421d89d734265b8c0bd9a18a5cf276435299d59302615a75cd19f1d723f4ad19da3306fa6754d02805f319a0a24c3e809901fa1d042ba99e913b24b9ca01926f2a1e275c988977caf6f5edcc60550f819210ec02f950f0512552cb7388a709c2148c2ce91532f6e047476d8fd3340649a2ceac43b301667549df89d6b3ab67a49739a332a362764cea86a52f160df421d89d7343e67a44ec99d50d7220b4a97967d09b26894cf4946913b168963a092f9282216d4d0c5a1fb43e6894d1999e913b2675435293112f164b9ca8d837d087646bcd1d805700ba3f3c14f919f347a68e2d1dd3110876543c9438edb27f649047e7840d29ca0f0c1e09a3ab44b1d042b39a25114e138497c96a12de6572402b99ef09c2532c1e183c1225e64c4d1659ef881a06a49d599ef233d572627088a72a965724d049a3eb26364c48df5a3fa25e4692d1ec3c307824652d1dd19f232968e620681ab03524eaaceac43b30166752d1bc993239d4c460e69310a5e3021c9785a2382fa4092d06cfcf23764c42cead2e713ae10eccea817b341a506c3a0966909c2688acead2e70e826752a8dc9d924d6237c46e94112cfa546ad19c43b301668cad1ac8a709c2444ad19c9d133d24b9c4ec926b0d62237446f9411344f1d04d135153acf6454ca7b945cb4635efc065872aacd31d04b3452e7b3d22764aa5843b136654ac203841106fa05e4a65902506be0b5445684e122264b9ad17c28913a168b68ca820320065b9ad15c22304324652d14c17b0825689eaa7872ab44b1d8413f9a18b4372294d0d5a218afe22f4d1059fb90c6421c26f99fab447196c8e15a21a3265962b1ec9d90d4a58f2c52d603314a3612d0fd55d29a2442aac0d68b2b0168760b596f4b43726a44be928aa07b3b4c0ff548f914e3bdca47903d06e13b460708ed0b4331d042b39102a8c305eca3093c0b42f02e4b0855cd8b025732b79c16b2de568567f689e4b42718b48b65a118a5a435acfcc57f33f1683e31696e2b413532c208595ba21e421ccad59f98d321d5c9e0585da0f66172cf4c9d708ca0e84cf4843b33f228f415092ef082605f4c6359f993ae67a445384e1071611941d0805f2a964bbc0ed81dd33f2638c76d9a08a48305f49205a0da9961032cfcd54b08761044cf594cb1db667e2d05c68f244168261c1805f08764a1c88994cb0821681e0a38234b40b017c1449940b40704c49d95a018e9a1cc2cffc10f257567f66fe9218b3f73e4c8e152e788760e0cb3d83551db60314cf552e3a5c64b9c54589d0b3f34a1c17887b1100e1f7a81ed03d06e567debc581d90e653ae60438eb8b3eb11d44f150b983a211ec85c572582d65c92b99c73d2e661caacf9c13f1fa5575e62595d7311d67c6992925d31b167be7728eed2511595e05b9656b3db05e40ed814d3081543e7728eed05e15ac608496b0a87f08e4a1f54658bf65192ca0c38b30c9602e3168406b3d710eca959241080d64e6c9c8deeb3d367a41d089d6b3d367a42b98899105226cc3a0843b2822101c0bc862d275e440c358876113a267acc0589d6b3d767ac1c1805f32823f7476d910b2a1e59eacf5c05f08f6633404c904f24d165060be81791f9e49a4ca059e9b3d23b7c22683b5265167a6aa5843b080e10440bc971f29960e0cbde8355115a0b549348edb09c2444cb3d532987064ca2c05c7572ef62742920c1791f9d50fe09f9194a6c70df41b0515380be0e0cb3d880705e1595e0bd82852cad5a561d08410a8d320a418594baa9a32374a995857a4f62a8c93c5641821259027cac0b9051202641c08f94b3ab1cac53a8730a3e315cc39557cf98ee41aabddc6f12d825e5ac9dcb9317220474afa993b32114c6698c82db2f754c6616d8356ab83554cae057cd850a61f2cd6c4dd0b8a1672cbdc56f32f558b675d8fd2b18304747e953b9a7722742bfdc74d25d141b6cda89d713b241b4bfd89cf083a28accdf98c1074a49a481558c19456273c20e8408aff741b421a89cf13a227644ca92290d62275c20e8a2b2ff626cccdf81410876274cc60962d20da10ec4e998c113a2276446e88df304a66b4be6562da50a54cc817960b0c0e0e94934838106aa6094b169024b1832fcc82f935b267241b421a89cf13a227644ca92290d62275c20e8a2b2ff626cccdf98c12632310c627934118ae319421d89d3246a34246c889a9135e0504be78dd11bfa347421c842f1c4a526c6b691f120da273c4eb841d145641ca8f8d2852a665024b0592b1074a47c4cea8c8320b64d2cc2b8b69114e417499298d918965224c7095531a563504beb926907020d546ac90252fb63f5ca688d7726aa583ca348403123261ecb4a981b1fc22df48a98fd5212a159c8df88b728462104963569597e6417c9ad9339189e4d0482d89cf08062464200981b240e6034ba29694a8d327444ec899513a637843588e251be224148c594691fa2553c63786cd23d5615e1d289cf028209aca7593fb2e36496c87c808506da615c0ff59d5939e10740a089d1086a265421d89d314561ac4cea825f0e1a1c9c38d96270372067c0d1926d04b251d47eb93a72f96400c29181ff1fa2462c30384012f2e4ba28a9cde118ae2744625948918c26384aa98d2b1a82) (ReplayFast.packedGroup 6 0x3d52d1cda3913b16b3e302866ab0af615c4ec5acd90224b72d65dacb02d610ec2035acb8f62274ad64c80525916b1e1c880b906b5405680a8d80b58b347c9b95ac382d6273aa5bcea1296d6b06aa79102acf7274c21d967aa9e30e6ca7859e784c2679ad5fd081048655928e6d1cd13a16af620d83a1275158deb1b8fce9f4f55c44e84f9993b226547cc566f8eae24c4b375333871603f2af4ce2528ce57a4999573593b20c1cb9a502193a60df48104f9d9f3a3e9c96156bd9cfe39e483b847b06693ba6a658408a743072c0bb81392741548e3b082850512548caef55a381960e0418389d105025a7cad180991d323ba4b5e8fd2abcf274c3d895e6b193301c4e78bf124ba6322a7ac6b729e95cfe49a973ea133276434f899521316aee087837b0201421635c9084a15b275c7e982a521594e0e3529382b57319e4b65531da63a623ad5bd5272ad56ad66c39602b40f08e4d035ab39d3e3a5c07e55b5ab6a3f3c02c9004a1c33d1c8705ab185f65acad57d6df1fed6ab68a792d8a74b05ac9d259bd821266f2d55c43b2de56aa67f589e4b54f4f5c9155aa58e9e1d7c91051c9a392071ad48c43b35216a8e302945ab543275c0a091acb53f1ec4b2c50b9905242e44ec5a9d93665f02d4dc7b12da93ace7608eb306715226625953b18ce5222d4cc60b0c124832d4bc52d1132167ad4ad59d2f1609343955a938aea0d52d48da132de6273ad47c9cf083a05049cd816b323d4e9620e93a4b2df4094ab358fba3565ffe7e9919f2ffd4c7682e9211181e6364626931d31f665bad46c481235e551caa25a8b856a559ac8dd3d732356a2618580b906d23b52d43c16b083a66fad42c9cf0c4a4072d41c75122056a067ae8f632a6169fe20b840ab4fb0e04d3dd025245d58e64029638b4f33d7c9dc5a7790e6535ad3ad1af341961ae084986aaaab3164aaa57efafde37bad39c8c70a722182c7cc09331f1647ec8f89ceb4e3037c071926cb4df4c6c1d09284b4db0214ac15a6badf23f3ad34c8a721f9699e4eb839b235651ead32c39b2825698e2bb93e0b41b496cd065a618dd64e2ad2fc39b086a103ad2ec391013616a405c81112c214c367af930cb3af3424ceb5a5b8a525df2d2cc94f1296241aab5d56b24ba273ad1fc09b0b7603eab1ad59d0e8258d2ab8c9d90d6255c2cf5c9cf2b3a0504936550f932a654c4e8809923894c9e358927eb42b5e2c35298baadc327644c996e0a9d353a44e754eb939e09aca755223a446685276ac82907020d6a991c1d113a25e2c0ec95eab2df41749088c0f31b24cbc8c7996f18864c849918ed5264d53c620e94f0b0fb5e2c0ec93e0b41f15d40609102b46754fcc31577d914e13842cc4f97827e0fcc956551ba2164edad09c9d70876684ca8d8f972efa68ccd0789d91f2e546cabf838300be61f4a879a0513a249ac98d9a3d33d55df6d1989d7341e5df43a0838300be2764a8796e709c2229c29492f9347e55fc1c1805f30fa10ecd1e9241081d5df61d1977cb47f532c20d841d225e470c7a68fd50f0668fac60c7b1329d694623490beaa37683cd19951b263649ac4e89a5113ae0e943a08f9709c24be42e583a33181695e0bd840aaa37683ca879a3d3466546c4e89a5113ae4c447cb874109c24be42e598c0b4ab464cb7f5a538a465b9ad28da33341e694498d926b13a2275c8d783a32482293421d840ab4a3683cd19951b13a2543cd1e91af33d5693e29485a4b49b50fc75c5a4b8eba502a7f7c41904e23fbaac1c1412b053e5e2ba856700be6334d0789d93466274493588df11ba553ad24c8a709c269243c08f96b49315ac3a093c92a9e3dd49464f979f2e1f5ad23d00325a968de4ec9097346d691645697bca1730c5c41490b8b48704e48ca5a0f93ae5b8c0bc817d20ee275cd0784652f160e8493b86b12ef62742d07c9d7346610ecd0787410ae6684c1d094110e5569068408fd301165822780c13f257e4ab41fe94aa9e070ff47818f0107f642049788fd2ad4b425cb524ee7877a3c0c8ca5a318be2662ad07c9d73466683c3a08307070668c41aa5975850a65d2820d0411dce4a1a8f8c74123e164c62b993aeb3df422c99455c9af16072c7aa55fba37e57ead1cd10b24f168f61829880b47743349a7577191725dc44475a258a4657ead0fd1a927c9680e0a38fd2b447467c18096b29fef59fc7e75a1b8e86686ac4ed3fb06ad6646c679991313a3fdcc06976eb3d352a4338552ba952470ad19c43b346654ac7718309248245b44eb552bb46610eca95840702f24092ac0d59d2b01454633b9290b46768cc4ec89b322a20e0c1aa80c50192496c4eb5151b466276421d840702f226cca8798812651602e4c0910eb46768cc1d089d6b46768cc43f888914ee10ecc059151080e05accf4874122a65d3c4eb5153adce1384ade8529225e470ca64968eb3d310ec20399e92dbe67aacf4d71f2a1e6202cfdc86733f53b7ec639944b467543c1839159018a03248d4988133d54546a658410b47f444cd1f9150b06b159c3a0912f0e8260d2a87d50f34663b7ccf4915334663b7ccf489d91366688c4eb515393ae5df602f931b074a49a493598cd13a1688e1d296e334464ca2853c9d90d4a26cc853550faa1e2744bbe9a3313ae0e9476f88a724c6172cc60c37d00be02641449269020d5df6d1989d7074a)) (q (ReplayFast.packedGroup 6 0x5e12dd5d22928ad4fbe3aa93eeb7530c1ccd15ba78d625a444e85147a37e451ad28c2750506278acdcc7b133713c4678896b334a15bd60b996f4b74b071433d89ceb7470e04b7b5ba184f66532dcfc75d230141f64ec93a320f95c5eb8b919eb73b275440f914cb7372da4a8b5b9998ca31eadcbd91731315aa62fe96a8b14f605cc5358f193a6347491a98f09d873ad47618338b72b306460d86850d162792cf4c62533d160069479800b72714b42d25b918d726bcaaa2d1bf371946c68d89544a507654c23d9282b71f41f44ec5b25b64a2762dc6c73f36f94a3694689ceafc748a421d88ff0f1a4f5cbf15b8b9e8a4b12dc4c433080d6e1e7ea943b0a761b72c91c5ff32456e164ec86b92dc16e0ece58d60a14b08e48525b8182823a82765cecb03314a6e270874134364a6abd2c9cf02825e92859c8a721654cd646e879126696dfea04846530ad6df62939798af07014cbc15b7b93a246c4db15b79b0723f52d05d09736494a36270928cb2870a7cca150a3a146682adbbc9cf0e821384d3488a7346a42d43c193c930694eae83f93aab6eb5f2cb73926cadf70a7cb7d5b739d7652dadb8c97936bd5eb609997acb6df48a4d6d5b6d9fa253dccd35457b5b6515c2035b6baa9668f2c1dd43930756da6305814b1f9e3f649e48fd1212e42a2db3c39b081d6d964eb82a135416d8e2409544b6c3273c211925b0282624ab89c9cf2e261f7ca65939eb6bf3da48a688731fa96d763ae87610eaa40b44e8588185426202848c477212157fe3aa95feb6b7631c1d9913eb6b34ba47b09230b6af0fa46f05b5582f65b8ada9d0bd0282437a825cf2f1e4e3cb4a0484652b5e412c4ec51e1939e097c9cf4f899f121f5489e91e0b6a3032c8155b4fa82e1d242968a712ef95a5620d9694b69b502423289d51052615ada5cf1b23266c7ada4c67709ce19aada3cf2b1e4e273ca5484df23856d1627586772105661648c9984aeff3b5cbbf5b438a7621a44305b41933a1e5447f5801a93a6004ab55951b2a25592d9fc9d10c061d54a1d9156b67b0ed49d45b3b939e05accee5b3991821ec4b7f5b3785026192d9ad4cb2452103ad99c30535256cc684b9106b65f0254b3b5b2d80a64012c76c25f31d9697e20e9a5eb65710bc21c89e2b65360844ec9b2911be2374aa75b29b65215d4b775b298e4e274493589d4af6b3f3c92d97b4b64f06d409e8198a39b274404c91ccad470c1cb51520d97265edc5c856a793a60e2c15b96a6a8f353dca3c58c3b1864832d90d78b36416c964c9963f151249fad91d31b283e275ad90c44f24fd653e3dd89b30b06653c4ea5b1f8c564f1ad8ec1cb287d5e564ec83a12f296c6e7598fd2b6335a64bf75b17939e13843d88573139e1d04d3493c9114e3d9489791c3212a5a3c3c187e0b62b0b740be96f8a98f39e473b914f24d2531ad89c755230145eeca9899d22f62742b47d2f91eca5a3ad88d54b2f615c96b929b0fb426273ad86c3af080d46164ea914d35024612d85c4f7126a4282898c93122616c264609a9ea3d320bc8f4580993b20eb4c045b078a425e62898c8cb22616c162ba838106b56c0e1bf9006b3eb11bccfa5b01939e04f40da991eae8b3cd446e92deb02f4174c0b550783960984a835517aa2e5d144e74f97856e6b92b6ec9d72dba28f47cb5945b28a2762d7fd02531796bf68c1947f13a16bee2b38529114e170cd7cc4e10e821692987c46503b24c3a799c4651e662762d7bd09521356bd61d089d6b5e73f4427893f4b5e30e4417190d8b5df453c27b828101f55616ac289d2a013402460c935b20be2fcc5f88a2d18354c764eb841f124967eecfd89cea2a7454c4e7552b8f7e1e0c3e0952a9e033c044eb588b839e622a9fbd3f713a1679e06099e6b5473c74d515835b06a273abdbc5cb2f6d671e4ea88a7338d656ecad89d4ac27072cb095961904a6582c77c25b31dd533ea2e94cea95b0744a5656a59e3a5a92d35d24134d54136826931cb32366444e95a49b492273a76fcedf13b1585eb0b89d8b3333ca4ccc5079a0f22762d76c7b106a96b1e45c9ac6b4c310744eb550f9326543a7e3cfc734c158d639f9634b3d71d04cf54ed586163b52773c3bb1dcd687621a9a1c9f2f3e5c4eb5a4b8ace692ac60c81f318167b61d899ecb34f18c4cd3593d904a64f2c92d92513a9667eccf89d4b097612c4ea5705ae0a2752940c9332501655e7979956b0a32084c285aeb93b24a0c54f9278a2c7458c4ec50858c5e4212a7ac83d29e94e969d289cea2af27448ab92e8b47f1d84d1f5a1b9242686a988c3a526215eee37a97baa9a320b4a685305839e4c12c12c8253049616e412985aa5bf3c7c96f5307915a4c1a80ad0151afd67c6cf89670a5834b044e9563fac7e27628b5cf1f1e4a27644c9916ab5d33a14740956ab5cf3a2c743956ab5cb120419b5ae393a246ec8e657c38b3e5674be15ae185126b72a8dc9b32192546abcfd95308f65e7ad6fc47f08e6581aa5bd2ab296e4a7a873cfe321ce3f54a048f68ad5b5ab4a1685210b525e62ca7c81f329d4a1eaa592b09d3b4a2474e9286b5bb0264b3b5adb880e28a4208539fa73e273ad6cd78b2812255c93b50ffa1fe2762d6bc41b082143fe87f9108b5ab0e8c9df58c9ac323f52993d32713b1605ec0b98c8b5a701548614fa7b18e46ec7d35ad18a46) (q (ReplayFast.packedGroup 6 0x668cde690d8a583274430492c120ba6f345b452c18b824b0496c809b0a7a3cd43c883352bf24f5cca9922d25d248bc4d88fc6b24f56c44ec8307324d6d6e085803d01e1649ecf8838320ba2da4ad889d90e82273cc9399f120ba2da43a0967f139d649ec93978b03a207740ed89d1245e46a4dad9b6f37a6579c8095927b3e241745b495b113b21d044e7959d13ae649cb0b56a3ad46274c82f99f120ba2da4ad889d90e82273ca7983833042301c60798d91832306cdd2996503b202e4ace8171244e03e4143830713b24c24b4284632c755a8ead889d90e82273cc10870b0eba13dcb5193dd13a156c6ad8830b373667c482e8b6901720e041aa57579db65a7aad8db9b33e2417cad887412eae301c60798d90e7e1d1c60c8c1b0d163e3cbab89cf20ba2da42ca858b0b2e164c1c089d5296646bc9e989d71fde53ac92d91bb2ebe634420e939d2b023fc4929539d939e4f4c39f8c1b18326e9482e8b690b2e164cace814133d653ac92d9a7101da03a48dd939d2b02082497b8349257552ce05c89cf2966273c27b89d1224e53fc9ef94f7126a4762a59c9d32cfe5104baa924d204a03b4a599392b78713dcde150e9aa96468a95dd2bb2d654f7e4eb89d52bb213dc4e8875d1832306c34596d13216415c29b93df21d2232c1cd92532b015d5eace89cf02d6275c20e81412eae45b2d9cc16b20e610744eb59e7850a679a981c3692ea95d4e1c0830506a956c6ad8978b0e82273cdcd99f120ba2da42c589d7083a1d74ba98383260556068ef92cb2a96452a981c9cf01720c14ce1926101da4f8ca7455b18e826e6ccf8905d16d2162cad89753939e57644e9875d139e3f7405c8381060a670c93080ed13ae53a431993e327b6442aad8d9f10e82273c73c8e7d3736275c92d841d20ba2da42cb859313ae27540a095b12346552cd1e55b1a0ba2da4a048981229656c476e9752b72325e44f25b9bb3e241745b49b9b13666e4498196a337354c0e98194f5330e45844e7875d0b16237488593e313ae050420e94e936fe03a4ac054f58f6e5b42dc8db9b33e241745b4859326065a8cdc887b529ea6ce43db89d33766442ca0c9b3b01364edc82754f5b3e241745b4859337364c0cb519161330e6e443da89cf20be6ce43db89d33766442cb3f8fd929ea6cec8dd8fcf0a6204d49db9759249663449c55b91a2c2273c2c585952606165c2c9959d111e230446185bd1166274c8d79b3b37223f747fb93d3026a565478f8f250b2a165c2c9959d13aa5504859878112f2533c7db9348b6771aec9c756a38e825a444e7530390522752dc8db91354d5afe08496beb73726cccf8905d16d202e43a09b9b13666ce441489d4b737274c1c19b9b13a2273c358858b2606273c4e8858b01da275c20e95352d7667aa981c361260605c44eb841d132a41ccb5153038eca5aec98189d7083a5074bc483a12ae16e6e41489d4a73b46ecab5975f13ad6ece8859aa6b1af4f4c2055209980e4974dd75bbba9126382de4d06f1ece52a2d39c86934e55e9e8a782e521b16f56215843113c56c461d09b109e8b0e4446095a89f133c9c26e8f890faa3d143335817b02e4192b38c9d101223b0c94c5495931e5252de7d31b32a611248b153498e761d1c4f253a3ad7a4e8a9a3d34726925e746955bb9b7726f3c5be90532ce26f545f997a7139e6f24ddd816b2412273cdea857337761cfcc6b89d6a413310c0ec81d11896320c62b8c61311e31dc636920928fe07bc0f69bb317e63a14c8b939d37356ecedd98f2b240e545c5b49b3b02d66b2cde589d31136425426e94cf0fb2552ca6597b0b7936f3c5be90532ce25e9cdea8c0737922fcc9978573231e522cd749bb30e7e273cddd89d731af52fc20e93d533056f56de78b7d20a659c4bd38bf337aa301c99798d701723bfadeac9cf377605ac204841d13ad6abe10e822101f55cfe3ca973eb78f1b0c89f9013b2a6482ade8c0b91dfd4e764e7826b301a00f49ce5bcf83b66f3ac74d54b0fa96f3ede79bbb03a263a4de89bcf0eca159c39f99f6b1d30764641988f31d2273cdb781d90eca404cbc593030c126f1c0ec876520265e2c98195e7139d6f1e9749953060e44fac74cbf3139e0c1c1c0922f31c62da482e932531d24cbc6039a8713ad579e3b28609060e44fcca9923136b216e4800867102d66f2c7c395e6a0272fcc4e7863337a62da482e932531d24cbc6039bcb13a6404c9eb8fdd0f226f1c46098e2a02718248ba901332a60c1c89f5bd3af161824de99aaf2cfe3f749eb91752026654cbd45bd38ace1d9430489d309ee6f34de3879127ae14f48ba90130b82654c2c7913f06224e3ab35c9352cd56f46ddd89cf0c6650744eb5bcf83a22742de6c39111820c1c9175bcb8876101ab5ec38b01320accb5e5bc983a22742de3c9d309ee24d486c5bc5a0ba4cba8aad15525a96f0e46385c0a717301cdd75155aa96410a8ecc62f23b13f1e40188011f8e45549c55bc1b2a644fac6ec57331b96efe2b99710b77b06f43385bbb8742275addcc1d113a157deafb988eb76f07640e89bb5b3062742dd9cc4303b207446258c8313a2315c630988f313231dadd8c1f503ee49b29cec9cf18da549c0f7939cabc7207caf15baf981e6362dd6d8e103b2320abd3c1d903a2320cbd35a25913215b4d125889b1122742bc2d0f12002) (ReplayFast.packedGroup 6 0x713e14480990172041aabac2892ae97136829916116f9712e9f089ceb893017c3325c478e824602e22c86732fa6722900d54f0e824802d11c71b0e3e48c2d58dab13445710e92994a8b8833f34a9d51c193a647047e75c3fb78a62d2b51c38f2d4558069e49600afcf4f5cbf35c3d98ae62d2e1dc9d10eaa48c2cd2c423334970e649a87950ff961a61b298689f67278cb598fb2a55b4aac51e92acb86f6f9c3588728b86b274462c918318c25f3ae19c26103961cf43839c31b6fe6932bfad7f513a942e641489d908ca42e2829d05331b25f64b4b9976b85f707460797d9241260ee5f99976b7774cecddd4ff9a0c23f349a0953b1ff15f8e21997e2a41f707490757db9a865f6acaacd4332a95f5e6a197d6a68f3504caa5655acaa4d1a819d6551a59554eaa99346a0d731e4835588f98f2623a804d009189d45de8048c50a673402499c535ba6b6313a7e6d35b18a141869ad9338aa2f545c8305065aa2e4192992d5171899417682e9324a42341749085053a0a64c92788d4cb2452104295bd269256d3c267848f109f8b4fa49b15a2193666882a95d52b139d51860bf94609f933f247e28fcd21da1ec4a2e5c138196704a7bfd31b1efd3b260d48e931d9245dc81952278c52489ad05da0b13b16136c26983ab75311ecdd45b5fb6be2752a3ccf2528f16c162b99b04b67f1a84d9f5af3acfa6bcad51cf25354565863d89960ac6326ccb1858778c4a1d3c39c8734b80b237ce025007871e401ab74c41b2dd142a631190a8ac3b274404c961ca14b42944e8551faa3e2762da5cf1d369552b61ce94acad4b1ad4b5259999e4e666278ccf171e323c3c7859876ad5f2094b5757a7a4525e9aadbc3092b6d60464179810b0ff39e4c3f5c2d81923a42d90d31b36416bc69149af0b34f1ecccd3593d8d3a64f2e15c7b1112a3fec879550d8f625432e14c52d35f1709e2b38b7cb84b05ec9c858f7870263dae11d52f1f316eee9a09bbab8431afc35e90de9ff363847fc5bbbb7763fe2e0fc9d118b2460c99f5c1da0a64842e0dc30527a170664e88c5923066e62a03c9d118ae4914dcc4f5b8d323c8431485ef2d494fbe4d9873d0d324fbc8a28f5b13661ac44ca95ad37ce237493f53dfa81211948b15ac3b4266b0ae0ac3e507c60cd2b84dab32e124a8ae0bdc17104620a41c09c1512ba259c4b48963105e20b41859b51352640ac06280c927ae46a49ef991b0e526b6c4e8922908f65a7c04c957b1e6a46c4a035c17b82e1d844b4896338326f9c3945c19905e20b49eb5c17905260dad85c62f0eba6c2ae0adc15105260dae0ac9cf12d2258c417882d37ce3d52e09c5751ea9634e23798d2aaab4c84aaa5c11914e5a3ab64d6c9139d703e914843521a56fd61c19bf49eff0e6c7bf90bab81b275c1cd841107aa4acae05d8853419635e21198d6b81324d4b0f5c0787ea53327bfcf7f2f897016302957ca58b274c87689e512564b12bf8cf3f2fe1700e85086050cda3d0cb105c0192ae2544aef5bff8c4a18cca0e89ceb7fb10749e98412b7f70da41ac541ba8366c3adfcc9352d86495c7ea5555b2be5552768d08101b23b42dfbdb6f21416fd602f98f8b7e739f473a98c734d96fc653a85772cfa4f5cd855007851e11d4803523babea645c91d9206b7df3b648ca5bed915a22041ad56e9a9961074b749112ae275174b895beb84fa0a3ca555be9b7ba52dab32d3792cc9663649a998cb7cf15ccdf357b5a7a65ed2df3c5751dfd6f96a688fd09d9b59c476658cd80be6332df1d6711fa56f861578eef066d6f7e1838f94b7bb3bc495f5bdb83a2520adecc76104fe4f82b56d6ad1fa140e61d09038b7af3a247408261233e021c0e59248a31f4f5ccbc52d3a75210449ea922928c547768ee92d3115a0d7a997c9d91046265c8b15bcb8afe26ccd845acb819615d48814fb7939e52a4312873d203a3f5426f90ab238642f4a6592bea99f3cac79387550c1267a2acac73114ee1cca9c5c41d02d6103a925d4cb08361f7adc5db8b25b15d662708f64a77b274434c875727793fd6ce58ff5319d4edeba39262a833276418392eab6cf10d4db3567b93a659ec02f98cd056649a2dd9c633081d4a264e982fd25114ade81292b69f2f023c7599610a2ef45dc0c34ec181320e2cb048ec11f2d60ee7e885ef307541f673f8e771cf627648d4907ca6e30eb422f57ddb19e5f74bce9370a7276ba49479898a3b3275441194d4a7bf5e2c0e898c713a23f74c8d587f93ae39f4c3f512793ae0774c63987f854261fac08c6b730215ca64ce9728a577229cb1c53c393a6425484d893509de4f0abfdc9d11f8e5fec8764ff182d65b8aadbce7d1cf656dab00c5732c014e7613591b2a967496ca0e4f8f8ae6567adcdc9d9214e2a8ccf2563ba12e2762913c6b90eba59a2a6cd4d90b416e96b618a7b2c3d407e914914f0fde407aa79d003010a167aaf3c381020142a630190a8b7a71bc411f89d0abf335fc4388d80b79b2764411963ca5830c5c4119276b6231074d8856d19a3e274c9a3934b30b2554ac93c2a51fa566d6a7c8d60b4ff10b4d3f50e9a1d266d2b51c28d200d67c6cf8874117e556c68649108a03f274c1be901eb3e31cfccf895b12d46649c82e8b690b22162c3a389d309ee1d744ec905d16d202e4a188381060e6bb4b6889352582276418389d308f6)))) (q (q (ReplayFast.packedGroup 6 0x568e4e881e32b460a041c09670a18b5d64862502791365432bc2c8ad23454fc66899214af631074bd85a2993a623743c88f2313aa705ca3c510d932a4432c97c6a527fd5996b3289d4a07b073c8ad4ed99db240f2d5fc3a1297d4bfe83298b52bea6342bb5c9d3126a5daa809d3fb29fd57be4e7841d1d415dfebbf8e9b020552bea5795eea4ef5f0493b92eb2f16404ad25c5670eba692c9f189cea41341749048bf2b85f301ce175801b00262d2bd1d8b12fb65e76bce8d26ab430e0cad04fc5b2a64f7adc0c9cf04be6e0274cc0991d3140b602d902ca80705c412f8258ac2705c4b095411a8225a444e7554389ae5fd2cc0c9d5105e66029c3d38734795046a0895430196500c7e28408a807550ca08840928060df4bd180990502032cb3b89d52a864fa41aa8255049e4fa486b9a1120065e04b2496fb2a7d500ebd182810132500c0659ba32e6a2754a9c94112a860df41b680d901c2592497f90251f9e5bec2088409086e10b412a994d357e5304c9757a3a822550c20497a306ca0db4a089543345218943ae9b45115a5cd44ea80cb2a720df49f4824f04a609541aa926127e253bcde584112ef646bc9148437085a54fc92b96b31fba0accd1e96fb249264bcbc2910b2a96400c8a7902723be430ce1990871d525d9494a98e4af471d74b9a80cb0c4a0df43a097a327d20d549309027244e1aeca728fdd29ea3f42a72d53f2c92400c86b57a3a8221024aa1c37d07460e94b1395432f465924a9f925b29ca22b402d9acd256a03742e584e322755396daa973507460e94b1389d52a72550cbd196492a7e496ca7290f922fa0df498d839b38061d04d2789d51fca1e0cb829438b49f1894270856913aa2254d2787612769693e92b9255237e693aa1cc1cb04c25e02e01c9d5112a3f5c3a085692dce56f4b50983f0eba148ce0186232872464cba294d129423f54a62914f0b5e4ad486196ff05a6269cc66891f2319700e92b925524e6700c8a3897d134e2484aa65273a32652847e857a393aa0e8c1d296272f4643e444a90032a8649ccace826109c24392939c3a3074a589cbd18fc5039649cabd1c0eb2a8622b4801874109c24392aa1c3a3074a589ca01837d204a0d84dd1925b2c92036480190d706a93d3e7ea94a909b63d3c2ed92c8a2875d6cba092d4a31b17fc8c689052286244ca6b5acd81320a0402d8106a8070df404c805b2805451e4c4898f09c215a48a395bd0b8e17248c6911d213e247cd665a29887668a2a08c0cb2821633627094ef2165504620e89cf08321054a65973506fa5044dd18281319a550c20293e91f8a5e8c1aa88ad1dee2754a9c81cb2ef65accc9784e10e824a34da99a2d139e1b1ce109415111a615ad16c5732b7a68b42349886a2a722344449152b25f072c13080d92492498497358cda82263348be837d0132500c02d914f05026e8c20e89cf08321054a658a4d2e6a2754a9c81cb2ef64ed4c9786253436567427091c30cf2403c1aa90253082182c87887190e221d7c38d92f930ae25e4868500fac6215cc20395c72b7a10dcc435411949a2754a0d81cb06fa50441aa93e922fa0c2c1ac88ad083a273c20d94cb2e6a1d743a0900f20b260d286dc75d0c4a4952c1ac9d50a52273c27085670c4a66b492b98352386436c3c19139227a19e4a6987d525365e6c7cd9a5912a6692a807c37d282210744e7874109c20d6445690e520b35044b8d837d06aa4fa41849059083a273c20c8415276a403c13a828334a21cf4d8e500fa8225c6c1be835527d245f44ea830906160d64456905922b210744e78419082a532c5269735276a09843ae862504ea0a0cd2896b308e611a480784d9363a260492590030a56082c92a83bd0f0656e4a69524b915a27544e789812e02492c837954b2c863eda807c9d5139e686c31290df2386403c33a867913024b9c36291a320de54c44d7954b24a63edad8ec46908e6105420c96b304c26c747d98ee7027242fc7e7834729ca3ae2a08d411112a2752a08c9d5083a273ca0884e10e8255b4b9a89b3083a273ca08841b29965cd43a08569139e1894913919322a555b629190e4a167464c8598fd0a8230984a08992eae6b276423d9734a8232934a08841d139e0df420293e91f8a55b41aa88ad2bf63a7420e89cf06fa4fa41aa809703c25924801930921ad3a76a9f82b3347a5bec4ea8e9d2a960f0c1e0953938ca072c8cf8261232a5c0c105524b915a45144ea89812a8157ee20e89cf06fa4fa41aa8fc5115a2934ab6954309ee24d43d894a723f657ec20d87b1126a532c5269a3d13aa552ca9c924b284a200c400897d12f24504e3355fbaa7e592480191af083a273c2b496eb2bf5719e8a189e4a9cb060ca7251d1939e10748e85c658ad2072ce325ad7873610ccd6b5c6593aa6d3c8cf82072b3a68b2e31c0c92c357186c5c94ed2649717e7908f230d76689ae2ec9d903a2547ab8bc23b23565c5ac41c46931056cb60859b2cb8b7275c1cd92b2ad2f275c20e814125664ac498d94092c7d67ae3a089cf083a67aaa8ec309060a490421d916d13ad50164e88099280a28c4a8e590faf161d84c8757e591fe6614bf2505da0ba6364bec9697378955de34c9576ae1f6f9cb875c59aede55acc5a5c57a63e5c2cc479c55a30670f2e29d8d929fa414ad92d0f7364971464598893111d) (q (ReplayFast.packedGroup 6 0x10740b586a5130265ecd9599bf38ea15d4df3856b24a6425c8e792832a1e40d47cb82bd2736411490e92f4b8eb5b0439f86a524e1405e0b596e2acf710744e9967b074a405ae37dc6f13a971ce49a910cb8e34984ba493a8b8df275cb60997b2f3a26044ca90dd13a65344e3785750ad6425c8158f98b8df260429686a50e7e505cbe589cf02d61074cc193d725ea20bc0d39a6f27155e76df394172d82705c45389810a5a43a2b60d28f070227641839a932d82505c4ea56c1939e05ac4ec94bd13ad4a3e94789d90d4a6e6c4ea528fa51e68444ea528fa51e275abb3d76713a54a3e4e7841d074205ac20781a713aa22647c784e325e95276a4e928f2d8155162b38f2d2a894e266b693892f3a35dae36cd6d26a635dc6ac9c20af3b4d1cbce9954a84b474cafc9424b8d72e4c2ed8b90b2cf02641c09966b8d30e0404c828935c25e0c2ba9798a41b06bc9065767a12a5d9c7ea5c6797262e44c8b85db31595096cbe9652ae0735fc6c090bf32225562e32d9d730d94c2668e89d3246a5fcacc5cd1d13a66674cc55b2b860e0c2c97354c18c16630ac86c82f32193fd66898d271fe9404691a97f2b4031cdcd00597598de6f4c63654af9d163a24a5759119e4e3ca4b5550059e5e3cc4b5550bf9d023a0ca57513793aa421cd87598ba46a62c27dbc43507364e2ab60d6c12ad5510e7139442b61f14944129530b4633ca47989a309e831e04aa753c1b2a66d62939d2730ace15ac2b7857513aa453c9e098f324e54f064ec8981212e494c4e8902b1f3155b64ec89932dc94376d6196e2a4e749cc4eb84f713aa43744ec83812ada274434c8663296226049e088a71e8214b439f914f361e3cbcd3c86e31f6e662c05c93b9139e42f404d841d34e2040ad87d56d13a243744ec89950d32198ca5889d524e62604dcd93c1114e3d047ea87832dd266fcd8787831302229ca0b84e11eb65dd489b990ab61f273cd8789951e721fa4204907334de5bb4a975b0fb4b2642c27192f5361e4c6c85f5b0f834e103a9ddc9d91ebf6accb5d5a59a77e0e94d2c5137b30253da86ed27309ee275c1c0830724e655b44e8869913aa229c7a0852d0cc65d3c86e9af9226e3d7c9dd513793a21a64453852d282e6be405c811135da584489b945ea1bb0e84331956d13a21a649e089d5114e14b439f914f139e4e2c86e9a87361e0e841839005322265d4808926704ba0994a60812136556c3e32e8732a26f026c89b5005850a032c8024e9d9d3a6c3a939c9d32ada274434c866327825b8c4eb4ffb9ff649caab6d56d26125dec4eb530989ee276435286630e7e453c929865d2aad3a76cef941d2bf74c6c853556d93aa274cd6196e313ad3ae61209294a17f197c49a84ef33893b9e01d925ab4f3274434c9a78b71b6d647ea5a798dc669e4dc64fb3a63e580a929c38129213ede4e8943b1faa4ee42938f5f35f156e627192a0a4975f746b050ddac1a5be427190dd0b35714e6079c52b63b27444ce93f2aa8b3cbcaa25929923e470a7bdcf7b3251694635289d8b4b35eccd7f549185125242b7fcc592dfe274294dc0cb22b16fd69349bf51f9d60d6ceb8d62a0b3633ccaa50d1914620043ec50278ae6409ac05c9d51046602a813c9b3204d403ea5798ceb48b5efcd225887b33a5402e10cd112f456916d22859aa24f275c8939944adff62e4b7f5931936664c2d16d8b9263d5c9621d9724a51b3f8ca57519ba2de466cdc650e5b5260d54065872aa5d711dc1ce92eaaf4740ccbd1577588365dd2aa6c9d92a5e4b9ad59c82f25cd5aee84b926aabb350444eb5b93a25e4312a5ec3a129793cfe185888f13660c1c4ec4f419e823cfcdc95aab87426aaa747c5ef35453a7e0468109020965664e88e8132b14a9e4e792a71d3e03142ba8e8f2bb23a849e98fdd334e5aec88593e30ec20264d5956bb818a5aea953ce9f254e031406496bb93b246a40e89b8ea54f4a9caf789d6a04f20cc81352a79d3e273c0b8857502da18cc95381891d023a149cd81c324d23f7404c97090ec21ca484184f522154a9e4e792a714524a8a74fc9cf1d2e3a949538a2925453a9674d8ea522cd3a5e74b8e9f22cd4bbe4e78fcf27a653aa991c9d72356716a900cf1d1e3e4802e30cc07385e4cb4e3054a1a39e705c4bb4ecb82763b2a8a3c173139e1d048a3557393a231648c19572a28f451ca5089d7030605cc4e7932308ca0e84bbd92ef13a26f9cb5d5147a94205cc31989d7136629dc4e787410742451c3aa9c5d13a1451e23299f725dd5a66b4c916f0bb25fba8c6d9772fb71d745be5501b1625404bed55d7a306575ab7fcc612c07460cb855665acca580aa62c38130c93a567fa9972a94315cc4ec818302e6273c4d994a1308e274431990cf1d2a3a4c8818761298a52844ec86330306440c74a8e9336b953164e994c513660e44d4f89d4a98b026407d54a182e61d044e753559a26347ca7c8d271ac265546bc935526b236246c59439a48635b46b9558ba2ce562c0815a4fab2203ea73dce7b1cee05b4a59580bb0162752e01c7610eaa4a62d80c9cf083a6c02d66d40718865222a72c43b35b56e4e39f9b92b893453ce24522782d6574a8c0c0cb0aea4602bbfced72efe3f4a754c5d50a4e1662e19c41d02e6544ad42da85139d61d63129874b50b1cf4d4251df915a0d62b38c6a532f1) (ReplayFast.packedGroup 6 0x5794da789d5139e0504af28567352e2934296873f2c8a5f2c8f05c2393023d6ce115b69ac8a05ecb7155e5b52e0e8cd2f89d507025794d0989d3282e6da4a688f5b2a9d5796b229a97149a2754296873f139e6ca40a097cb23c163ded4b9a5f0d4a2754dcd83a113ad697ed4b89d90742275a9e6c26101824f32b77c9d325862a648385a0581964562d4bd645352e68140bd827f27696a5eb229a972dde159c1c09b3313ae6814d9489cf2822274cd2f89d531ee6da2b77d645340a09fc0bd93b52ddd5d2e1c08354addf5914d0280cb13aa505cb7789ceb52f15cc4eb9645340a50444e99a9734be26ccba589d510525792d4bda97340a59140bd9862b52f681404c9a5f1366275cb22827f0d4a032c39f89d5352e5e7c1c081cb2742681cd809885247d5466a65841d2a316816d0289d4b6030e04d8055c38c56570a7cac9d702826d3495f5a05ac8a504c4e89a5f2c8a032cd028f9507021a947ad9a1313a61cf480b97930e4a1c9c7639a3129ee6d449328525319654acb805a3193a268147ca964534be032cc869a1313a6405cbc9872507023d6c4c09a3124e6708a763d64513ae032c4e89a051f2a0a140bd9a872c1a63b2bc9d02b25cd3e56d0989d334be63de7ad941729a2553ad02d64513ae52fc4e75017ac8a405cb2b9be7282d405e80b89ceb537106ca659a9aa02f275ca5f9644b4bf5914bca89d6b603023c08b8100b4f70e04b069a7ab6070a2cd81500fa932403ab22c9d52c8a6c04d2f9a1313a6534480b91452cf9405eb229b0134be1cf43529b9eb83f4ce4e0f5a5f939e697c80b89d7350e273c0b594eb34e96c0680b96453602697c04c82890172579c08889d5340a274ca68914537bf229caa79c28b603273c4eb841d202e05acd809a5f13aa6f7cc7b960d1f2a0c24812925b2f263b1c20781a3323d3e56144809901726aecaf389cf02d66c04ce18f9506da038406e9adf25496f7ed2f90172c8a26cc3529b9b2f3e6f7ad2fda5f13a9570668489d31a3a48d4ae05a5fa02e5914d2f80b9070243740bc817d204a498286ed0dd086a45b44eb5a5fa1ba697c9d693bf13ad697e1c090170172697cd0989d113a65914d0d873d21ba1a94b9989951eb63d7c9359ab3365653dc315959b09b23cdc47688f311e2239cdf69a010e6244048388759100247d487692e3244621e497d57338702405c05c9a5f3426274cb2289d1060e229cd769732b4bf43744e7816b34be275a86ed64513a24374c1189d5321b3d6cc869a1313a65574df2582393aa275cb2289cf02d6405c05c902b139e10744e88981132a1a94d378408a1bb275c4e890172c8a0e0405c89d5130243744e998231eb64354185830734623e6286ad645202e43544d98381245d68c6a6886a50a5a553c4539af90222584404d91eb2792425ca7b9273a4e65a4ac11d64513aa1a94c11830b114e273c4ea898113a22654d37938b29aa41b2c11d0172c8a43544d989cf02d61074b9c89cf0282608a86ac9d12aee4352b99c6a5132a2604a5088dd0e7a6f9ce0b93e12b365ccc84b85252866632cd1886cb2daa18d436450d593aa27444e7816b2c8a2654352898129424c6ca0e5a9b912a6a6ab22d64513b260f480b52dd923e4b72b22c9d72c8a276423d83a121a959164ea90172c8a61a44ec9a1313a6275c1d09bd12aba27443ab86990e7a15fcaca8895318a23043d886291fa23cfc3c0945d100a1ffcde09906b0036004bb7586993b2405cc3480b91dfd61a6b22873d13a21a644eb901713b20e8418397c7070202e47f7951f227e61a40f981f508ea51849d48761082a60c4b42956503364a52c34c9d907420c1cbe3838101723fbca8f913f03e607d423a916d27524f44217836530d25a14ab29beb30cd501668898f0ac8b275c4e7841d13b20e849d45017a02e2754da79645139e3edc4eb5017a02e275ad17da2f2809405e80b9645251e5a9c1c096c1230e6cccd2c96a729a22752d2cd54f1eb66da44ea5187a02e505c4ea5017ac8a3edc4e7564593aa5b04b22928f202e461cda789d7251e405c4e79ad534b1461e4c089d70702106c9df974f35aa4c6c1d29c7135fe0c2ccb38f9913a1591680b96c124e6591435285670e7e1cbc8c389d113aa1a94d2585670e7e14b44c088a732f66cacda789d72b3e499cbe591e9139e106c3e787c70b664bd484b909b036a06e4941837d38de4752b22c9d5202e5b04cbd964532f65b04bce8f5eac8b274414480992c8a275c4e7816b0a5a1cfce348099365665ec4c083810d4a106cba79ab3212e5284941950f067271bc2ba9b051f2e0b749cd92f4b8df229c296873f2b3e3d1c3e9973baab25cea80bc9d7202e71bcda789d4b8df405ce3796c1251e27541c084e1114e4374acf89d336666da29d5d4f72ecd67a62ff99e8b6d3274414484e10d4a1cfc2968981114e65ecacf94d134d215d47e898850bde6da48dd93aaac8b1384453959f37ce13844e886a50e7e2604d34954d212e591494194c0a02f405c4ea89cf02d610742b3873f0a5a5f2c97a81a722d9405ee3789d12d82405c4ea89a9135e273cb3d8381083a05ac93986a50e7e14b4453997b29a224d4e3a92f509c65f2cd3485990aea1c5c390954f212e65a43028f810baa17742ef85db21f63f5280bd01713a971d60b581a722d9405eb609c6f13a2273c80b80990702))) (q (ReplayFast.packedGroup 6 0x419497f8f2f240d53b6c5a9afd2edd3dbe7b786dc9f6755ccc2956d5adaa4fcc7d994ed2a2d404668e901113a5401e81d974ab6833f1c88b546da40e4192c2fc79133f7425c7bdc9352219512ebf79b19114616729f9d6032da93b9e49a931b083627444ca87550c124434cec99c50f2218cc31293d733663f6477392f4b5ef182449a84f70eca43c2ae6c997126a1e54304909712114b864e785ff0ce623fc7c292e0ab33177c84f4e9d93a2182449a8e9cb66327443aa8741362618942b59b30a9b7645cc0659b389de66ca74ed10521a56b0e9a896052c1e4d7ab6acc5718c22744b8599d338ad48269089208adcb27644cb96e4b63b45dca9d53bd9ab25702a50c9810d3e2654a50500f9a3a3424b9e9405201d652e1c0986ab55715c4af15a919fea501280ad3612426418c80a9330a01f3444e36938936d159d6b3a9330b1ef5cf46b695011a2271b4693960f31ee5dccb159453201e4e22a27d44f2ee559d690c998b2ce93faec299378b1cf639c7f59232a9fb53f482e5445a69e5112aadc57d2ab5510e47888e31bc237c4a215347a46a4d1acfcd23533c55116b07988726ba514ca2250b79ba242da851c9d721462754cfc89d33522275c4ea99f913a6684cd5589ceb523429c98d9a90b3f32754d2f90a3103e67e44eb994b139e10740b583a1081167e64ec89b325cd652e4eb90a313aa652cbbd9a130742697c45e89d10d321d5ccfc87b12e9e22543ca93bd363a5b52ca5d0a313aa275cca589d335863a72ca5d0a334be275440f994b29b65dec4eb594b93b226cc97354db93ae536c4e7816b2979536e4eb94db02d652f2a6dd0a334be22e44ea89d70742207ca6d9a130e7a652c4e895990f2a2674da195cd0d326bdc79893f31ffe18042f887611fde026c9d484152996512c4e88699133a3ffc04d93f30e9a1d643b080b9112a1e5445c89ab1ef61c5449599fb30be2004a3692c6a8976304389944b368248a4d958381200e5f1cca6546d8222579ad7bc7b1112a1e5445c9af7212a5b54a2f8f4309d2517431996c90f0251b2a6dd74f13ad652e85189d53296536aaccd5cd103e2604ca79598a9b7697cdf398c0b297428c4d99808b3f7273ccfd891f2441617ec2f994b13c9568605c95a0a02b4054bcf57fda6a265b4db4599ba6a64ddc9ac999b2e9553f6a7e9baeabab3a7cb6695d4b0b735ccc8898a2a41f414ca7e920ea16f375485b50a393ae697c4ea90a3139e1074c2d86a51326208c4c09a6f2751616e85189cf02d6275ca5e89d8a147428cd2f89d530b6275cd0989d30f2a5ff4a6d86a52aba425ca68956d2e3e6172a6dd7fd060e2762c2ed55d0626231c39e985b30ba4f247ed908b27f645b487a97a729b55ff6d2f89d53426274c851985b2ffa275cb1b86a52aba425cbbd956cac6f697c4ea9a1313a61e5439e90a330b65ff44eb89d907425d3cbe09b8f20fa079c91793a9065a532c1e092d12c6e627449a93fb248222a4d4b914f256a493c85a93c929b5428e05c90a334f65ff44eb83092ea66214d0650a3b4be0c84d3dda7b34be27644c989d5379a02e41c09260b1ef4d84c7b59fb939e67ec2f890a32d914d7e6ea9467279a528c909935eb4f702e477f5445b55a58aca229062affb2744d2f80b92ffa275477f9a7aa88b511474f57fd8172697c4e8899d0d32275cbfe96e313a61e544ea916d245210d4d9a8823130226bc4d49a6f277e4ea4774841d1ef653444e7993d0e7a3d6ccfd90f930966c3c454909529ee51ccc055b3581723bfc4ec4f7b939e1cf44e886990be24fcc7bd87152d915b564e996d528be6cd4dc5593d8e4264f49e457fd817205f40bc97fcb40f4cc483150b79ba2275c9e694a324323a7c83190b727434d84ad9911b1bc15e7eb0292191baa528a8f0d0631ac24cc46b992192c0a37d4da7cdd527995f3668e89d3246a4d2ab22cd092c89708ea299b69ac1e58acba5d35d2ee663de9098df526bf418c90c9330a1d7361487557d9981e5f62a33d46726bd56cead9935ea79b56cc6f458d99af2362a9a9cd7726a54cfe6bb8d8aa0c3418499f533ba6764cfa9a0d06126814ce699c9340a427389490953319c4a4cc2d56ce2724253a7e71393309f93400c8054f09936627628a9c87f22a55906b589640a24f449c4ec5717ae2e275ab4bd75d2d2d635673b98d49d1f1a8474756bbad762762e22c86338896c96d9289d89e1b3c3478455db8d46576ad81c47f3605659e73c9966b61f6c3c4ea57b1af62275a975d2eb13b13f2e7e58fc8a8f33c8ca3c5aa39e426a8aae1c56f2b85630ec6189d0ad4711fcb5152ada55a275aa8bd3252a2d6d2e2c19b4aad4b3c84b5253ed8c664fb2c43d88733154c9682e9324ac83590474f839135593ae60db826904f2048c75c5c4f8702713ac1ad555306960eec1d96fea41f483cc6c590da19a4d42a02cd0928096a0e39b9a82b52f274c46390d8b4f727644cb9bccac8b3444c788d60abcb15fc3ab93e0b5ef274c45c87b135ed5a66e029b6cabb715acaed4f8f91323e3ad8cdb190ba65a62d2fc9d734be57944ea964502f669ecd4b990d279a2742d4bda97074a0e8cc7b96452bca0304ba5838134f66da44e99a5f352e2754b229af52636708c9358fd70f661c9c92d9b1f229e5f32ba5c9d132ce4094ba55a7bb52e63dcaf289cf074a69eaaf2c9d713aa) (q (ReplayFast.packedGroup 6 0x59d44d989a90e36571c4eb8d1d18864824625921126b65224e1a8c5918c227448c18c832e1666749a093432f9a274ccfc8d911ba21d7454287611bfa301cbbd961d090261cc9128d5936ae374468e8c432412312c908935b291270d462c8c6113a2460cb85999d26824d0cbe689d333f2490c9a8960f104605244eb839b22361d745be874f0ebe301c1ed899327be4a14a3d8979139e2fc4a00925d378a55cc6898d27319e3584cb6962b2b66484c8319331243237d49e68dd52c0a649c9bc5b5793a25dec1c0839b2236320c5be8ebd36ae0f9ccb780c93866600cd6e8ec8b24f649c8084ec99d92101aae3c9d50ebe1d3c4eb8f512cea26a4380871735d6378468e8c4316d24824625921126b65224e1a8c5918c227448c1871b19065c2ccce934126865f344e999f9136636446e8875d16fa37f4603977b1d7a490c411957d380a1e5432b8c1b2c3a5ff4ae389d513a663c45f984e134d251e4db655c797e26f146ac957335236a446b0561d9ab2662ac78cc4316d248246258c5918c227448c1970b180e6f1497f8d1331e235646b04ebd9b2237f468e8c431ada403c6ac998b26a66da4a29933f29326064c568d732ad6645c6b0932d287b55cc7fa5aeba2de6c64bf785291142167ab3acf5113ae1d845b4921118864d6c90494892682312ce1a93432f9a316463089d113aa0264d8d977b3186473cb3a922535d650244c9876113a20264c6189d70736274caa4977b070237443ae9183287a275c1cd959d0e82273c0a0947b254e0fc48d583d7233e6b9475e9634a87b50f40e580cb2c3a571c83a9c5b2bba60a411b82b127d26b9493a8ef91e0d50f668e89d319065c2ccce99f91ada48941cd911b07022a143ae87611bfa1caca5285751b22600cd6e98ad1ab24d3ccc5960f28a658acad9921322224cc490c8df52ee64f34dab8dd507ce65bcb028e931ae6103c6b0841b280959d63b089d513a26c6c04c98c30c16274c4eb83811ea23744542875d126a59d438c87030396032cb48988938b6475cd7789cf1fca19ac3398fd50a525b9ab3ac9d30ec227544e89b1b3186182cabe8d6d1bc25dec3ae8b7d16d24844621935b241252249a08c4b386a4d0cbe68c5918c2460c6fe8d1d180e320cb85999d33f259d4ace8741139e2fcc0a09bc5254e4bfcc5691ff1a264d3cc78938926b24d749099111266248646fa9773207635cc6ac8d60aceb3474cce89d333f235b4542875d0ec21caca5285751b226b74c5691ff269e583c9ae92131ab259d48885927b24e675ad33c9d707360504a3d9a67287a557a7a8cf51136626a438d87010e2e320c4e9893513a627544eb89d12ef634746218b692412312c908935b291270d48c18c5918c21d745be9c6b302e5d0ccce99112916301c99695731a26349cc6793471b224d049a197cd33f23744542875f1bfa4c2426d961f25f2182cc3984811bc26c64ac692432ffa35646b0530993a627544eb89d12ef634746218b692412312c908935b291270d48c18c5918c21d745be9c6b302e5d0ccce99112916301c99695731a26349cc67934726824d0cbe699f909de37443a7875f1bfa273c5f993091ac66d8c921882313264f7c96397fd1bc20e6c240947b07b661cadb1cd6313ae2744bbd8f2b1e5237445428d6d27124d4c6b9979f1bc21204c39860b0cd63d24e084f518eba27444ea8f510e321c0c0659691139e136c97c85db37453d464e989351ea156366b6938926a66da2963d93936325fbc91088a1258d3d4664189d31a3a310c5b49209189648449ad9489386a27448c18c5918c21d745be9c6b302e5d0ccce99112916301c99695731a26349cc67934726824d0cbe699f909de3f7c7938f2913ae1d3c542875f0ec237f44ea838101326c6cbbd98c3239e182cb0f866b139e2fcc7a686871ea21074984958d07364894d75940912f225f4a3d9a6713ca0f4ccac88a1081e073c0b99b6310ba4c52ac6cd631ba2275c4e98de1205e35b49c493531ae661b49ac977326c2484c8889331243237d4a518df12b1a375447594992c0a5bbc6c852c7901622d4963543d84ce50f2d8dd95308f6473a93cda9911f96bae3ae876135d649e41858381013261ccd4591c5029249a4d6e9b1b2bcd624e06589d107020264c4996b6a0eb27440e5848138b662248eb58938c166bbc3325a958d721aeca689b6cae2f273c4e8954713ae106c04c964724d26b74b8b81cf23766a549e99892ae2f275c20d89d107365c5c83a543d84da0454a1e5be5926a4284df25477926a1824878532383026c32bcfd60f2c565dcc9b09b69242637bc6f890630806246499895972f3d42b69af924335854d7e6b69c6d26ee583cd5a935eb72f71acdcb5c5b8502032cd6e5c6796fa2da4a29933f1ae63584e338ff4adbb2df44eb839b1a3a310c5b48ff52aaa71acc938fe32dba5024ce355bb93ae106c1cd80cb2c8e0e04a8993d5082224d40c1818127d254fcdd2842b086251d495b9399012a56ec1b383632006716caa5950b25aa5024b6e90ad365e1d8413b95cf2cc6639484384710671716e06589d738b64c8ca3b9b2eb24f275c20d95f5322e649c9915c67b8ce5552b83c5ff2e0d671e84399c6b13b617c87f56378c4642cab8fc5670eba5c7ac2ec9b30ae65714885940aae3f14e42e19bc2a5ff27448c18c5918862da4ab9976f28d6) (ReplayFast.packedGroup 6 0x1074be8931b202226ccca78f95212e0a8490f5011afa24c6c4e991b513ae1074204967515462744b488c831ab21d745be8dfd1b2240448258bf2a43f3f64cd2504b82e61e5449a89d7083a2a149269aff2f7a6d9415091f3115a412c959833130e6182ce0497e4a02334746218b692412312c908935b291270d462c8c6113a2460cb85999d26824d0cbe689d333f2662c4ea924326a23744b078795126a37844eb8c07378a4bfc7fa8d6132da5ff4b158def1be25dcc2009985122e40549039010aceb275c20e81410eba1d84be8931b13a20e0404c96752a92551c90f84812c8e61cc93481491d32579c8eb8fd334ce04548dd97af08d211acdea96f4aceb5f4446f88dd2a9e274404c838113ae10740a08a850eba1d84b48931b081205ccb3a89b3369a47c47ca976336ca5c2415291bb2e1959d64e989d513ae1074be8931b0812493446e88df0eba2df44e89691190659d4bde8bf3115a1d0427090fd36d93d469eb9be4afa35f444e8977b13ad52b6a56841d2e32544a764d5471d915f46be88f5113a62754dab89cf17e21d049a38fe913aa3d44be89b57139e2fc49a3940b0c4a1d04aab89d70736106c78c84109fd3229c27090fd299b1384d0d88a7334e208c31289351326495ca689a372d864a147e889af12f21814842866d299a447c31d911d227a43b445a8fe91fa95b764e989d513ae0e6cb1788232486364468e999d16d24844621935b241252249a093432f9a67e492e911b1ba237f460383812c3a0d54bfe8d5927d2358464191612db93c6621589d70836208c4e8839b2a92264c1f183e707aa4f7c95992ab054204e4c1589d121f23c64c5e966306323c329a3cd1d18862da49048c4b24224d6ca449c3513a2460c62c8c61180e6f1492e98b52e8666749a093432f9a274ccfc89d50c4a1d04aab89d70736446c6e88dfd09024d1c4e989d5070234746218b692412312c908935b291270d44e8918318b231846039bc524ba62d4ba1999d26824d0cbe699f90c4a1d04aab8dd113ae106cb1789350822624cb6189b324c20d649f48c8322c22df475e82d929194d1e6849405114e138468890fd2712274c68e999d280a4d1ccd38d0913a202641c0862524ba446c62194d137ca6174d778d91190658acab98d5933ae3584856540b8ae626cca0550ada6f242b2dabd7d113aa6d5c41189d7073639d4d6d55efac8e6bfa73ac9d70736264c1ea93df28f563c66fe98f1201d6d5e4e897d113aa35644eb96910736446c6e88f512306310c5b49209189648449ad9489386a31647a589d72a8e5a441cd91ec9e97320c20e8dfd16d263c49048c4b18c25c2ccc5921126b652249a093432f9a43346b693531a3a6674a028d091a224e249ac8d611ae6274c603962b26be56ccceb92132ede418c99892191bea4f346ea96051afe3604a4c887510f66344c5a9bc517e61894dfc58f19b2226cc9ea95dea3db3b24b5a89b32bbd3eeea63925aa87b310ca29933f1afe3604a4c8d7310f66344a1e8d60afa327544e997d11f762754be888231326274c49a97c52afa17fc8e789af250a25e48f68b7d2dc23644e0292431ba237847a88b692422310c9ad920929124d046259c3526865f3462c8c6113a2460c6fe8d1d2d22320cb85999d33f25874a6896992a9e5abc8f59c4710be2fcc8bc98f109de45bcbfe4fbb939e1d0445394d109c243f4b4c51ed93a61e5449a84f70ace231cd3992c31f3647b47dd91bf1faa4d247a55011a6f2625c80857d19ba2274c49a8de11ea22da49088c4326b64824a449341189670d49a197cd18b231844e891831bfa275468e8c071ada5f444d989af1352364491289cf17e249743a086252d86495cde29199316a5d0ccce99f92c3a4d3ca299b693632696c8b757d193a624d47a889d113aa6c6cc4989cf13aa473c4c789d1363635b46e889d71bc23d445b4921118864d6c90494892682312ce1a93432f9a316463091831bfa274c68e8c072d22050420e8c832bbe5c2c31286330c5e18c4cce99f917e654bcde298572fa225f4dab89d7083a2744b4895df0c6666fc3128141070258bc1d292691cea15cc8db95ef36c2073c18495e1311539d64e989d513ae10744e896912bbe18cccdf962f074a18943179aff1cea6d848db94d12a9d6d5e6849405114e5344e368d1127124f5caa793590a4647acbe185ab36322df4e325225936636446b68dd113ae37845b4921118864d6c90494892682312ce1a93432f9a316463089d1230637f44e989d51a3a5a44641970b333a67e4b0e9353244a274c4ea89d7083a050449a9b5716fa13dc2b39b0b334e229ca688fd10a4647ac8f285ab0b7a5f0c2d086330f8e4f2adabc9d313aa34746218b692412312c908935b291270d462c8c6113a2460cb488c832e1666749a093432f9a67e44d489af1366374449a8de1180e59d45f987410c4a5b0c75e916f363214a4bbe52259a12501468893892f3e35cc6ac8d60ab8f4e246b08d732f3d59d66b68d1d18862da49048c4b24224d6ca449c3518b231844e891832e1666749a093432f9a274ccfc961d26a636446e889d71bc237f44ea8c07378a4bfcc788d131fea35cc9c4979eb12727443a086250e62072cc495c65ae964bfce324ec98702108ca89924d351662f2cb7c38107c20fa41f3996f0192600cd6e9adb1d913d465b489d51ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24d430493dd28c6534484b9029229e516cac5863b22261e0c7ea961d8baa696ac1ac9d313aa275c20e983502e266fc065814104be5b7445399a723da5874312862f0e461c943859b8133a249b4a979b7509c614a42919b6d313a53dc3c09c330736642c95d98ef240a103c873980f009610ac8e4561d93a660d4b4889d7083a05c4cdf893523da1ac43aa961d38660e6c20783812b220f9c1f283e331aa71cab0ed10726361022e39d025066960d64e991ed13aa60d4c089c7329a24f5ae39d83513a659ac8f6583593a6275445399a723da1ac43aa98350e82189427090fd0c12534484b90290c7a516ac1ac9d513a65b7491a8d1d16d24844621935b241252249a08d09268a4d2c64198e12e7a678c8f68c4b180e2fccde296d5280a3444e36938913ae10746e888a713a6669c35887551bfa60d4319862f27ce544ce39952f1bc21e449bb93d72a9e26cc3848523319636447a3961cb06b274c4eb841d126a0e045be8c830d621d546fe8c072bbe26cc4d789a91b22518cac898351bc20e6ca899adb249a7052b0ed16f36d160d66e889d71ada2da4db4979f1bde37c4c9c91ff1ae62454cc99ae930695b768f686b10eaa5b74b0e89cf0e821894b1895571dfd58764e989d523da5874b6e982513ae5d74c3f84652d2a24d4a5e93d321a65c640ee83d126e15b768f6961d13aa6094b6e89d523da5874c1289d32d065454b93922921a55a0e8f6961d13aa6094b4156dd939e2fc4b1896dd13a6275c20d893521a6544c0c181812bdd5b764e989d513ae106c8f6961d304a24d4869839b082261d43129ba5210e1d04c2389a9135e1d543589c470ade310c5b49209189649746039bc51906715c908935b29126384aab963110465b74c13948d0c125f9cae6954b2052447c9978fbd324a4b54a5489790b0a427c7d488b526295a0e21189d30d621d544eb893521a6544ce19863302da577c4d995eea1a77014304998d1e3e434ab0ed61d23da5a0cc8e9631139e40e44eb5683ac3a63cc8f686b10eaa711c4e786b113ae61fc1d094bd236a5a0c4d998e2ac3b274c49a89d523da275c20d961d302259acccb93d70c66544cc2f561d93a624d44ea91ed0d621d541c0961d1ef6273c3a086252c626b2cba983552616609c1849b312a7e56ec9c89106b66358747bd89cf13a647b435896310eaa18944eb8741359643e4a3b84f5126a106cd9882d938193deeb0e89d713a647b43588f7b297e54547734f7b93ae106c4ea91ed0d621d549bb8f7b13660e6ce1991b52bdd5876ac889d313aa0e044eb841b1ba247b449a8d6d0eaa37f468e8c4316d24824625921126b652249a08c07230658744eb841b13aa47b435887552d224ddc7bd89b31d9158764e78bf124ba1d0431298752c626e94a3b9bc5263e6b2c8cc8d91229e6bbcbe7982b21f2600c6ac8c8326865f341b3828d04f64334e2b9135269e5874e339b691bc20b64e064f7b9bc22da49088c4326b648246419bbb29126384be689d513ae05044e98381083637448f686091ada1ac43aa8dfd1a3a312c6038f7b0c1224d43aa85730ade15ac90b9b3330be0c2492693d7334a3eec3324f7bb88e2fccde29377136626bc4d48d911ef613bcb6a999d2c3a67e420d86332d6a66fca63965135fd67e6cfc93531ada607c81492fd284a708a7bdc41b0c12265449a86b10eaa4f7433386330c5e18c4b5a93e7337e54bcb288f7b20a26bfc3c8803b1fa266249505c23a3fe708ab6acb7d38ae5b545c98b912bea1754c685377abbe4f9c93551ed93a62754d4a91eca5032314940572b8c4a5caabf3c93511e62374bf39096b87f273c5f8925d387d51e6db6878f28f13ece9968fb326f161b66b68d611ae637846e889d730da4ddcbb993612426444499892191bea528c6f78df11baa100c48c959721d55dc62b988992ee147b68f689d12ef6275a8f6d1ed139e274c3a097d113aa669c45384e121fa425a8f6c9d313aa5f444eb841d23da669c4539716a3db47b44eb8dd12022310c5b49209189648449ad9489386a31644e8918313aa5a44be8931b244a446c6ac8f4aa44b27548f688a713a6669c4eb841d028237448088d1d18862da49048c4b24224d6ca449c3518b231844e891832d22320cb85999d26824d0cbe699f92fa24c6c6f09225126a237c46e909731e2577ca97954f0a4637bc6f886332f86239448c8917261a63fc7ea51ed93ae107480889d12d225f4498d91b527ce47b491295dea023274c4ea97d113ae1074cd388a720225c5c4e895472d222a143ae8761090265bcc39501193a6275445399a72fa24c6c46f88dd212e54bcaa7852323d64044be888df11ba553cb3a89d12d22275c6e88d091a3a310c5b49209189648449ad9489386a316463089d12306320cb85999d26824d0cbe689d333f271b4688940527124d646b68de10eba2df43a78a850ebe37f44ea8c07314e36444d994a523e26a7c3a38bf311626f14bf79c64b14f34745b4920918963184b85999d1a123444a02938924224d6ca44934126865f344e999f938da35b46f0900f2f3e37bc6f88d731232245c6b19207314d5c5e411931b11be237484b954f0a4647ac42b9580a023275c20e88572b01629ec5399d6aceb59d4808967513a25a444eb81410eba2a143b08573136647c4b8b501193ae70cc4e895472bdd59d6b3a89d313ae) (ReplayFast.packedGroup 6 0x3fecd2a99ad278a16fc2db8fd525f25c1cadc59eb9a4e35b49a9875d13aa610c64189d7139e10740a08d591ba2473cc2b9271236e263c4be873b33d64a7cc5984e3319e59746b093891ae64d64ccd993922de3fcc80d4fb98eba53d444c89b3105248ac86786bb0d72442c8c99a550f0257542df90831f723efc3ef5a7fa9ea442c9154fa7a00616dcbe15a39939e27448f68c0716d22fccde28dfd13ae39ec6219209189648449ad9489386a320c62c8c6127e635649a093432caa4334ca1857313aa22644d98829071635b46f081411ba22df497f8d1320665e8c9a99a391ab2310c5b49209189648449ad9489386a4d049a189cf18b231846038bf3378a320c9f99655219a47b44e88dfd13ae39ecca189d5105202641c581411f4e6ffc31983a322da69fc9b794b324d210dc8128fd9207a4d8c9eb9003313e0d8c1b397452312099c4f1834d06753e9e8f689cf13a227546038b6917e66f146fe89d71cf6310c9048c4b24224d6ca449c351906316463093f31ab24d049a19655219a650c41489b316fa4bfc68990331ada5e8c7d38573113202641c591831bc210740a08dd11f8a27444eb89cf02826a54aef976336fe6c6c3b092a71d753f1668f99cb26aa50f46b0986d1ae63f14744919f2a86273c4e8882913663e9cc2180990716275c20e87610ebe1d3ccb886bb0d721bfc8c9888f13a202641c589cf13ae39ec20e9709233e4684133826d32a647348b193df245224b44be9b65342a635c4f28faf29e547364e880990716275c8d091cd32a611cc23f860b27be544447e90c736ca3cd402d92692a6e5db48128ef726c5550eaef872d0d761ae4ace873b0e8e5c24bc0820704f60a34801940908d64f7caa185a1131e6c64c739006b4733424cb98d61271235cc9ac986d31fa347c3d894d1334e6a54d4f9a3924e222c445f897d2b3a1cecbf792a72e9640ec6c098ad107e58e2744cdd11d12275a7e2dae9322e4dcab84c9d1139e0504b84919f23423f14103597193a2275c4e781412ec66dfcd8d97091d773aec8d099712ac13a267449819317e401a7d3c9d72f16073cdbf9b651f4e4f4c9b759439ab227546218d9132864934812936f1a1271b46889c212066571c90a972132c5650e6c88d5913aa275c62193290746650cc408d0938da3444e1090332b8e485480f9962ae4352bc80fd005203d4d2645788bb0ae6423c9a4874f220551160b9816d35fd53b63af874f2465610e4bc9842a42b31646b68de11ab227546e889d71886571cc6792152ae67164d74948b384563f660398fcaa0362c4a8094af217e6034b85528d8236278ac0bc761389170fe6039c3eb323310c5b498cf33224014c0b92072bea4a32ce6d9cd26f1407ec4b9572a97352e480f95cea92b4664a4a9023a332509481155d58ae6230ce2893489d830df424082b70ec21d7404c956730e60d4c0a78149205a3b0491f599bae96666c81d9c5930a5596eb2d89d4a5d7275c4ec8465060e4bac6f0912318ae364468f8d6d1ba25754a7c94ed13aa3564e2c9444a9db310c8ff916f35d253b2e2ccc4329326064b2d9c58abab364485bcdd113ae27546ac98871ac24d4c6b9960f31b258ac85b97732c0a4d846bf8d8129326ab443d95d520c56a66e3695c6b7b737444eb8de12f3e2752c7ed853295e42fc8029897301a4dcc5c98b912bea1754c7e56bd860e11ecb5e9bdb07564ca28d8c38b056e27440e584812ace0a0404c8309205a46c2b2dd9752cb6565aae3cde11ada3744ae389d6b71b521cdc6595993a2275c3b0875d013249a4cac9a992cee5c848d0987b2ac147b64eb91ed306a18943199157139d60d6c1a91ed13aa701c4e95157a97a2762e03c9d7238e27641d09c07114e1d542329809060e5064ca992ed126a18241c09463290e6d647ea90950f161e0cbf2975d139e1d04a2e918135d9701e4eb89d907425e543aa951f31e64bb40ee9c47139e61fccd256dd8ae6275c20d89d907425e543aa951f25da0774e238409139e61fc9e9583593ae47b44e891c793b211ec0e88465060e471a8f6c9d523da60d4b6e89d3304a62743aa89d734524f5cdb686032052701c4e9982513ae68a49eb875536da180c814989d334e1ac4d8894ad22ae3e44b69982527ae208c3aa9c0131b626bc4d49c4529a5701e4e798752da619dc4119c01338d7156be79c5520d55b764e996dd23da60d44ea98250d621d54e0389d323da60d4b8b89d4b80f273ccd3909729995c5e4eb841d304a62741cd89971046229ccd386b12e2e51e49ef860328f624d4e03589db34e617cb4c583593aa60d48f6989d3702274c1c080cb03b2705c45399a70d621d544eb96d32ef65cdcce89953126a6f9ca3185233196521c8838fd512aa41bac4ec9d5306a47b4dc086b10eaa62743aa86b12bbe256c4d99c0113a66f9c881981f07020c1ce0b88a713ae5d7423283a102825dec20e9b11257e3bc4a8594852c6a3b640ed844b1d86638c49a8fd31db6521c7ef8f6929a6564c19e589d939e6f9ce235b818c4a273c31994bd13ad60d64e991ed306a273c4ea96dd37021d0445384e121fa61d431299a70d621d5430494d12d76425c814945b0e4e5a3c31d8783222567463588755126a4f74ac8909735de441adc0d1ed0eaa60d44e786250e82274c4ea96dd3596229c27090fd0d6261d4cd391610702)) (q (ReplayFast.packedGroup 6 0xe84cef81d102e666eabcfc9d72f3e4c6c46e9bff26e626cc9f99a7f16f94fce6218b692412312c4e78c5918c2301c5f99bc519064fcc908935b291270d4d1c89d126e6409c68f999d1ab2621c4d9979f13aa490c9a093432caa43348c18dfd1bc237444eb91ed25fe53e49aa8d6132da3d0c68498fd26f240ecba595e91bde37c487589190802100c48b9207339e4caab09ce7b283e0e8cb094f4393662754453882311be2374aa789d72636107420489931e86464c447841d081205cc4ea88231cf6493442998812b0249a4cd291bb32414dce4ea88a72f3e237c4e788dd2a9e47b44eb931b37fe10742049a39104639ec9b98b7d0eba440c39d87473496253c9269329347a552ccc091a329a6425c2c6885310ae648ad25d31b13ae6ffcd255373af3e4c6c4e79adb1b222754d1c882313a2229c4eb841d0812490c6ac8c4316d24824625921126b65224e1a9341268631646308c0717e66f1464193f32caa43348c18e7b1bfa37846e892ff1a265e8c9a8960f26e626bc4d4894f32ae65946218b692412312c908935b291270d49a09343139e31646308c0717e66f149f99655219a4bfc68997a31b2237444eb91ed23e647b44e789d71bde37c448a99cd077e68f4a2251f3affa35848f999cab2cb3424cb98d6132da5ff4b158def1be264e48b79773122a664ca45996520294dce6c889d53472208c4e789d72f3e4c6cdff89932486320c73d8dfd1bc235649b99a951e66615caef897912fa1d7cce6592389e21702c0ad4452b5f0a84d1e4f4393ae3f6435d93d31e666d928f9c2e1288a49348f957ef93aa37bc6f897ef11ca246448b88a10cda19947a195aeb4971d7498d9b6f11ba264c4ea8823349660544a9910b09e2648c84199c929a66daca22579fb472264c4ea8823248635646218b692412312c908935b291270d49a09343139e31646308c0717e66f1464193f32caa43344eb91ed1cf637f46f0916327be25e44be88a72f3e26cc4d78d91339a2df4de1899313ae4f7cdb28efab78734246889c2126a26f0ccb68d6132e65c84ab98d271832306ca358d1f0d161a14ce4971f118e4254a6b9496b7873744b078d090eba159c6f08d5913aa275cb159b692ee637bc6f89b19123210042018917202a625cce7957332e635849bc98531a3e5344de1579f93aa68e441191ed139e229c4c9916312fa25e44eb93df248635646218b692412312c908935b291270d49a0934318b231846038bf3378a320c9f99655219a39ec6fe8de11ba2473c35d86b9352a347cc43999d2f3e15cc8c99a21111e61445be93d722164bfc9a48fd726aa53e4c9c8d612e9665b481d937931fa216c8128d092b4a6d94487939705b25a5abcfcd5918862da49048c4b24224d6ca449c3526824d0c4e78c5918c2301c5f99bc527e6595486689d52486347cc4393511bc247b46c8979f13ae4f7cdb28efaaf3f34246888d272e423584cb68d5913aa37444eb9b692f3e37bc6f889171232100420199cf312e633cab98d611fd56f0eb4c853f378567366c88c4316d24824625921126b65224e1a93412686273c62c8c61180e2fccde293f32caa43344e891831ba2275c97f8d132f464d44b0799cd139e47b4db28efab39b3424cb98d6132da5ff4b158def1be264e4bb98401122e664cce69014b2cb40649bc5721988665ccb9098cea6e737446ac8c4316d24824625921126b65224e1a93412686273c62c8c61180e2fccde293f32caa43344ea92431a3e621c9a8960f13a2460c4eb91ed25fe53e46b0996d2ffa58ac6f78df12bd2100448b89192c0a625c903937326f13beea228f95a6de6bfa995d897265568e66ac8c4316d24824625921126b65224e1a93412686273c62c8c61180e2fccde28c8327e6595486689d723da39ec6fe841d328626ccd1c931b2f12237483988df34fe47b44e789d1180e2da45f99bc51bfa275c73d8c432412312c908935b291270d462c8c6127e635649a093432caa4334ca189b313aa20a42b99adb113202641c58d6d083a05046e88b7d25fe344c81997a326a63e546b68d5918862da49048c4b24224d6ca449c3526824d0c4e78c5918c2301c5f99bc527e6595486692ff1a265e8c81991ed13a237f44eb8e7b328626cc4ea9adb085a10dc8c1841d028237449269881334a4e5c7ec836306ce0b64db68efb255e347ca7c935532ca64eca1e937330d93e56684997327124d64c36924d31fa347c3d89a9536da0b847ca976323d63d4c19d954b254e560495d9558b47347b44e78c0716d22fccde28dfd13ae39ec6219209189648449ad9489386a320c62c8c6127e635649a093432caa4334ca189b313aa20a42b988991bc210740a09843347266e4a7a875d1a3e621ccce8fb91ada35646218b692412312c908935b291270d49a09343139e31646308c0717e66f1464193f32caa43344ea91ed1bfa275c73d9943113220a44e89a393372347cc4393531366610c6f08dd1287a4d6491585731cf610740a09bff0c6618bc1d1936f296649a48128fd9207a3e9cd2a522b93aa226441499b91a3e1d744d98c831ab2310c91590cf38a21aec35c8d73232669546b095d50b7e3fd484195730d163062e28c75d0ae626cc414922b219e1aec35c873b0e8e464cd2a9c510b7e230cbf790832e96509481d4fb99a1234447dc86330c5e4fb4cf586bb0e0a) (q (ReplayFast.packedGroup 6 0x440c3af911f10461e54895995738be148c4d4894f21126054965595791ba5a62d75d4f91ac25ff48b79aeb12fa655a8b9cdd11b222da49088c4326b64824a448c8331c26eec4e8918318963164630970b2caa433468997a326a2583c8f6838316fa264c6f089d72afa53e46b0996d2c565dccc958dfd2ffa431c8ff5815921a4882da4c7410c4a136cda490fd212d64aeabe8d1f13a2460c62c8d91190647b49238de124ba37444eb8c43180e2da4e3597f3325637f480a592d93a2275c8f6994313262754411979f02e605b40c5992d27be4c6cc0a592d93ae0504db293291f9e46ecc9650c780aa0bdc863563789c2189cb1b5a538ada694acc8cd1f1a4e6642c66d4ef09c21d943048899319a3c948b990ff11125142ca1d1ed13ae2754bcf99432dd7189406594110e8227444ca86090d621d54b189b5906fa609c1aa93e922fa518cc4d900124ae237446f90731faa5bac2708f3921fa3f42ca1cd5916d24844621935b2412522464198e13776312cbcf99432c62316463089d123065c2cb2a90cd2d7a70fcbb78d13206626cc2b9926f0e8218948819c5f1bfa1d3c3af94a513ae5dec68989b30ae6275444c88290e8218946b68de11ab23744d0d9a9509c256f48c9944b26aa53e4447974b1ac24e247d78d732076474cc94d11d32522792b5ed79f23da27548b09943136615cc3a086252206717c4eb8e7b0e9e1d7c3b094a52f1658c44e88899105256441c5977b2d7a4c6c1d1984324d26d7481696770202453c92d90253052456ca799953379e400c2ea85df12fa450c7a789e5125a47eab5ec9d7028258c44e888992b220e2cd6d941d086e10b40c596bd212e571490090032b6e080410491b327a611ac11d9ab1056668f414f9ad2ad7b275ca0e818b028220a43a084e12162400cadb820127a65af49ef5ad3b5a63f4ab5ed953209d650e8f6979f13aa45841c58b7d16d24844621935b2412522464198e137761d043128d6d24ba35644eb8c4b180e3644ca18bf1378a715cb2a90cd2d7a265430486b10eaa611c6fe9b13359626bc4d4856f0ad66f9cbdf953921f2425c184916312f2708c6ac8b6924224d6c904948931c26eecb2a90cd17e249744ea89d7180e532c20d8d0909c23444e3691c32066571c33c997333265552e11d61d1a3e621ccce935338460b44863805b3892496cb255c239ab227545b48d091a22571c6939973319e5554aa89992ad7b35645b4921118864d6c904948919066384ddd8c4b2f3e4974603994317e26f14e2b9655219a36448f689d522c22df46b68de11ba2275c4e88c592ae6460cb5e8d1320665e8c9a98dfd2b8e3a54e119336ac3b4f743f699fab84771acc8b98ad3845650e8f6979f13aa4584ac8838b0e8218944eb9943132a182435887551cf66c4c2b7856b2f7e425c926902522fa718cb0e989ab28736448f6979f13aa45845be8b692422310c9ad92092912320cc709bbb1ada37846ac8dd113ae312c60389d118b2460cb5e8c612e1659548668dfd1cf6650c99695f538d6645cc5f98ad269e6da4a299c211a123becad7c3a32b5d3e6e3c68f9b30595e7ebcf91ed139e275c1cd843335b570061cd843335b5525618588232ad15e7e4eb89cf083a05044ea91ed1cf65e7c4ca8609292a11941d09c1737ce5cbccef92bf37fe1ac43aa87330e52552ce00873b0e8e25844d989af29a6539c434936924415256bcf8609132a273c4eb91ed083a05044ea9495364605c412f961324da1ac43aa91cf1366273c0b89b2313ae507c8de9b51115a45b48be9a6f2d0e41b47cf99c512f225f4a13954b076e0b5c7c45495af3e275c4e7841d13aa1ac43aa949513664ddaa4acb692422310c9ad92092912320cc709bbb2f3e1d543588609139e275c8f68e7b1bfa37846038bf3378a10740a08d5913aa37446258d9126ee26bc4d494952636237446f895f2f1241cc4a792d336de6b6caa7866d086e10b4399873b29ce490cc1297ef21a6711484b8d1f2da2534cb5c90cd2a962df4b6a92af31d6621cc9d97fd1ac253e4ce3946b2aa952568f6979f292a275499788a7132a275c4ea882327be1824abe982507061d544e78e7b083a050475183a326520c24193924d204a47048be9c2d2d0e45a4c4d8fe1250e64929b4c92d31353e267c48fb5263a246c9b48926a9cf6dbc1c1875513aa564492697bd265222b4d1e8edb2a960ceca698f6910ea21c443c9994a50f61ec943549593aa5e7c3aa86b113ae273c20e91ed26ee26a44d783831b222da49088c4326b64824a448c8331c26eec30489951cf637f46f08c0717e66f146ac8dd1189635b4a4a959107061d5430489951cf610744ea830b105a20bc54e97bd26524f5c45683a3347a3b6c9699b6f2a960ceca739620a92b3e649ef99bb1a12229caa990cd1d460e8c9349329249a40948b6917d1fae70b402d96871f3e4ad427194950e421c2487e92f91eca4f5cd8c98ff20ae617c7ea9c571a3e3f8cc7b5495a21a3cd44ca86091f3e37844eb81411ab227546e894632002626ca4a91ff0fda3f849a79b691a3e430cc3d94532562621c776989738ad3a8e1c187550d6218244ca89d7139e10740a0840937fe4b4cdb7914b28f64934b108905200219b48869c491de2100cbdf8fe10fda431c7e9981f1d464742cdddb651df55e7e4e789d71cf62744b09979f08ca) (ReplayFast.packedGroup 6 0x5954866956924861384d049b531bfa472c2089adb1a12106420a8bf1387e470ce108d112ede19ec9a899732c1e3584cb6962b090256cc9099063266248646fa93cd1baa58149bc901917262e44afa99173276642409098fb068e3c32ab4cd5918862da49048c4b24224d6ca449c3526824d0c4e8918318b23184641970b2caa4334bcf87410c4a36448f689d728f20e6c88d843313aa37446b6956906120c14dfe9c3f2ede344cbd193532c1e1384d04912f305e4664a29962b2b6637f48e5921332e64782a3cd1ed13ae2754bcf94792dd64582a3cc9d513ae5e7ca3c96eb23d951e6bcf87410c4a51e4df391030eaa2744bbd89d6b25b15b484b5479a8f22df4c968d0932862754bcf89d72dd647b2ca1cdfd11be2374bcf84e113aa229cca189931046490c6f0925d1ab2320c312874134d25a64aa7909722061d54a808d91136652948c99b4b2d02254caf18661338e214c42d9b9d330a4b84aa59696a8f351e44ea979f13ae5bac8f6547996d24844621935b241252249a0992d1a124d14bcf84e113aa2df4ca189931046490c6f0925d1ab247b46258c07190618943a0838322c6686cd3498e112f2554c86694791a3e37f4dc2973d1b22540430498470d621d544d79b132f7e66445b498873162715caa899ceb32366446b0932d13ae42fcc599555223e2fc4926917ca65b633c6938d1138ae4cb45c98b91332617549b459918e8218949218dd12ffa37bc6f89b19122e696ca5483272d95673ecc9932caa032da49088c4326b64824a4498e11a3e5cf49a093452aa643348f68c4b180e274462c918318c25c2ca808d11339e66446b05b859326208c8b189790e821384d349a1b0c4a229c2b989b3370a42c4881919310861d3c3eb95e3123e423ace7cdd126a265b49ac89d716d258acbfe97731bde37c448b84031232673c9038fb3202951e64119c0528f164b68f689d713aa5e7cb75992c9f4b3e94bf1592db286264c4ea88232f3e18943a0992d0ae626cc8819c5f24de1d7c3a797712722458cc21897d2c3a47b4bb889d708365e7cca189d5104664b444c85730c4a1d0488193911326102c21684372c5e4f7cb1894a52f160e0c4eb8141074a0e8c8be876113a2106c934936f24b6024c08095b7204a6564a79936308e65f52bb8cd5916d24844621935b2412320cddd948931c22754bcf8625325a26cce2f9943104615cc93797712da2433468f963113a2460c6258c5918c25c2ccce8741294a22644eb841b23da491c5be8993248637846e890d72636425c4a9841109aa48a4a7c979f325a435c8f699432c623d0c4e854f997e270fcbb794f926aa35848638d5916d248449ad9209291263846258c612e16621ccb68dfd24ba27546039c6b36925fcc47293791be2401a863d1932cb2671c42d92e0a1af2754bcf8625325a26cce2f9943104615cc937874122061d3c3af94a52f16264c4eb916327be610c4be90d72c3b13848c99659115e64a286bc9d70282062c100900321ad64b6bcf87410c4a275c8f68b7d3286264c4ea8823248637846ac8d91070664b430486b10eaa611cc128dfd362626bc4d4856f2f7e425cb0e932f27be25e4863955517e239eccdd592da3da0e0c4ea89d7325a4ca4c0e80c9018a496cb175329b286264c4ea882313ae47b4c96939127be45f46ac8b692422310c9ad92092912320cc709bbb13a2460c6258c5918c25c2cb2a90cd07063644bcf874108362df49218de11ba237f4205962f337e10dc21683a5265249a41ac982b06ce5accabe936f296646ec75598baaafb70fcbb78d132f4655f46e88d911ab22da49088c4326b64824a448c8331c26eec4e8918318963164630970b2caa43344ea9943248670fcbb78d132f464d44b078bf1104647b49238de12f3e49746039c6b358a4cdc30298cf289e64aaabed57d0c0a13847a090fd22de51e4dc197fcaafb264c6f08dd113ae55f447e99cb1e6a3584bfe91ff226a09ec753555596d24844621935b2412320cddd948931c25b448668d1f0c4a49746e889d71896301cde29c57310e55543128677064e5b2aaaad1ff2ffa3584a7c9555064e6ae4cc9592d93aa229c6ac8b692422310c9ad92092912320cc709bbb13a2460c6258c5918c25c2cb2a90cd13aa650c921992d387e5dbc68997a317e23644bcf87410c4a275c20d91ed16fa378492e8dd1180e45cc30585ff0c0a66d498d88dd11ca10446fe954f1be2440cbfe87611ac2672c74a82e5266e5644c019873322e481c06483291fca6204d7159b5a2e618146e88d911ab22da49088c4326b64824a448c8331c26eec4e8918318963164630970b2caa43344ea9943248664b4e1f976f1a265e8cbcf874123da491c5be88231bc237f4d6284e11e8243f48b79479336a5ff27a0c74113aa64947a09758b58b37f46e88d5916d24844621935b2412522464198e1377627448c18c4b18b23184b859655219a27549219c3f2ede344cbd193512c1e2fc43a0925d13ae47b46039c6b09b64cdc87e98cf1ac265b4b159773202a51e4d629378a2e7320c4e8918318862da49048c4b18b23184b85921126b65224c708d59325a70fcbb78d132f462fc4ddd9655219a3644bcf87410c4a275c20d89d53286208c9218de11ba245cc98d88dd11be10446fe954f2452440c88f875f36926bac4ea9b490e82189446e88df2a9e)))) (q (q (ReplayFast.packedGroup 6 0x6494e0389cf0e8213844ea9a6929ee3f6c3d990971d1a6d5491a8d0916d24844621923126b62fc482e9489268a320cc70955334263474b9e99e329a24f244d98d911bfa2a344d489af1bc237444eb859d38226c641d1926906aa4094cb38c57313a51b48075b55939e53443a084e134d24f2454689d707426f9c4b09c113726532c9d45c11939e1384a7b93a928ca5ba4a6587833822470a746ce8d114e2752dc9c9cf09c26e4a746c9d7380e26a44d789cf09c21c9c3a0859d3632166c8018e8d324a44040659b5517e226cc1c0975313aa356429191b92cb65924e05565bb24a48d46848b692422310c918935b20ba52249a28d1d2696433462589b31b2237f44d489af16fa37846e88c5720d63184ae0989d1ada403c9a99b6928a6596c8e9974333264192c4ec9d1313a64928dcc0cb1dfd3a364d98e8d115a46e2746dc0713ae05ec8b69229324a1c9c39289cf0e82138454689b30b3616747b287b301960e04ba983550612275429194f7212e3f6ca329a6b204a3a34cb3915d13a2176cb768fd4a9b72df45b4921118864d6ca449b9929b6483ccba98949d173a2c33d97feaa4f57c44e8551798862fc482e8c4b139e545c82a9526b8af596cb855527ae16549c6219c572e166bf4a4e4eb5a2166c6aa11d4231fa9515e0e889d10eae67dc21d83a128ad6e5e6b990bf3145536e9088c4326b65224dcc94db241d41ae6218b7d20a6312c62b8c6113a22da4908935b29125f3c8359b9720c94a366f78df123de62fc1ff8119251951b66218b7d20a6312c6308b6928da5c2cc478fe5301a645c83258c793b2031406498c72c2d51b68298c4b16d23184b85988f32ea51b2c92d925380e274c7f889d6aabf557c0818eb51d6207fac92c9cf380e274cd0989d4a20f274435889d10eaa441a918d35b268156665c98b91240e1774acc5661914e14a42e197c29f3756743a0929ea2133c8435a9108ae8354fc8b650f193a21d9430490f109d66712badd75b2e823e6aa4ac9791fd964b62b8992ca667015408e9332b80f701c4eb949513b20e84dff85670eba59843a099f72a3d59864e789d7083a52544ec83a1081205cce03875d37fe547ce2e978b2f522744db799532cc218242dc9230b80f275ca4a9795380d44e689c913d11fd701ee0389d7292a27641d08741324a15ccb6a9c5d13ad5b564e892ed36256496e0387410c4a52544eb91ed324a27443aa96d4b24b5254e2e89d6adab2764a8f91590aea67dae03d49513b247b44e79b7322fe52544ec89d70742273cbd8954b2eba11944ea9c0711325b5440f9925269a2674304875513b20e84dff9b6f28c619b4c1c8fd51f0e49dcb8c941ca69b52544eb9c5d13a16dce4eb83a1139e5ec4bae8ef1083a050423281d902e2097cdb956d5a92a27644e79c070ae635645b4921118864d6c904948919066384ddd8c4b180e2fccde296d52caa43344eb83a137fe5d744ea8dd11ada547ce2e978b13a24d34db787550c125b74689997328c619b4cfb95df1a1240cc6b093891bfa50743a389b138da35cc9ac9147284a40ecbd49953338a6d64a2197e4b80f35645b4921118864d6c904948919066384ddd8c4b180e2fccde289cf2daa5954866949513b2275c1d0975d37fe2754db79c0725d61d54304899d28c660e44ec83a138ba4bb4dc652eba92a275ce2e89d0b80f275c4ec83a136de320cdff9c5d13a21d54e0394631bfa4baabcfc9d92a3e076cc715495a92a275cbcf91ed28f258c4bbd89d0a8f34564bbd89d10c4a1d043aa9acaa92b52544eb9479073647b4219979f13aa70048e588a73412555cc089b89105215a4b1b96a131996e26a4a95570eca5e7c8b091ed28f210cc4eb839b2396682427089d5114e0df4dc4945726464fa4a5c9a9306aa5a84b13979b31d268f2aabd4952f3e58c48f694790866275c1cd9b892aae4c8c0c190252f71555e4ea95571046490c6c891ed28f210cc4eb839b28ae37f45be8d5916d24844621935b241252249a0979f24ba301ca4a9c0117e26f14625931f38aa4d0c8e58d092aa64334d0484e1223637446418741304a1d543589a1b38ae60bc89791c3308e440c6889c21338e19e433a89af349225e4c5999932642657ccb98d6132da58aca668d1f30a642b2aabcd9123da275ca3c839b3712555c9f497b8aaaf35b48f694790866275c1cd94571bfa2df46ac8b692422310c9ad920929124d04bcf925d180e5254e008bf1378a312c98f9c552686472c6849553219a6824270911b13aa374464187410eaa1ac4d0d9c57305e44bc8e19557308e440c6889c2138da466433c9539135e6924b0794532c5656cc9098f9920c625e4998999324324c84caf8df532e662449e651cba3da275c8e59478a92b52548f694792f3e275c1cd843313aa18943a097592396275abacc8a709c26824d6d91c3225e6924e0897590f065e6c3ea5495a92a27444eb91ed2f3e50448b05495a3da27444eb9479073610ccbcf89d5292a55a476094f1019646c43a0899309c26824d2990df35ae515c8a991c33086473cb1f86790cea3dcc4be908f23266aac8594ec18c4a1d042b991031d82472cdc2556993a247b44eb94111b222744a3c954923da27545be8b692422310c9ad920929124d046259c3526863164630918313ae0e6c88d84332f3e49746ac8dd1180e320c31287412e16) (ReplayFast.packedGroup 6 0x44ecd0d891f212e4594a6b56a187025e7c4ec9a95324a275cb5083a3074a49a44ea9bcb06a960fe3d88354ad43701c4eb96a1083a4ea2b50d79f13b2701c3589a950ace64944eb89cf0e8255744ea88a729a26044b50983f212e4f247e89c1128ca517a8e3c3a12f815e7e4eb9c07324a5e7c8e39a94a16f501485b51c7860e0e042b3846507425e548e3951f28322744bc599530eae4ea4ba394cb083a273c2708741276e515c3998f651ef246fc2d885b737564254c22579f93ae5e7cd4a9c07324a275c1d0977b13aa3dc40b594bc9ee36044a6888a70d621d5c2b389cf0e825574b5093c9307e3dc484b9c1128bd5e7ebbd89d0a0d7275c21292bf25563bc41fb8fd2b52b275ce039a9520d605ac8ab506bb24a48d44eb9c07352a27544e79a131a3a34245b49211188648c49ad8bf120ba52249a2934b09c2229c4ec83a11bc237f46ac90cd20d664944eb9c07352a5e7c4ea506b9ada5e548e38c8318ae41aca3693a9280a532c85b90b5362e3642bcfc9cf09c2229c4ec83a108ca0c1ca0c83312752532cb7490b52a966c5c968979eb52b64944ea9a95380e275c86293113672659c812809907023acc14489d5313a63b42ba856f0ad65aec84b9b1b247e630ac76d0c531da273ce0389d736726274c92841d13aa5344be1991b11be6db2c8ddc07313a275486298ed139e275c20e9b392f86646c9889967204a02641c08eb30512473cd8d950f3186701c862814731da273cb488c8317e63164a368b692422310c9ad905d291263846848d112066275c9889b3932ce3564918905b2aa64334e3683811d66526c14489d5313a2df46e88dfd37ea50149c4935930da675cab9920d20a948fe7cb923eb2374314c7689cf2d2264944ea94d1313a646abe1c9d72622659c8128099070205ac0a08289114e3f644178523341a496cdbf97c32df66a84ac097831db65d941a78f9b2ab16ce6c9289d529a25a64e0389d513263accc7689cf313a1aecd9c91ceb7eb10ecdfa83a32de53ace862977b13ad63b6e0389d7218a4c44144992513aa5344c4e84e10e8269a4c7696911d66494ccb4992509c21d04d3494d12d3165a61c0809932ce4094cb495c8b1db701c27089d50e8269a4c9289d7218a4c4414494d1313a63b49298f55324a2754a6884e10e8269a4b4c4f5587020264cb3902532d26bb2ae4d31132ce40941c084e10e8269a414496e72b924be47aa903f20064f6488594f72b6e570cd06925b229e5becbdb95749d6705aca5e59698aea15bccb4910b212e6c6c75990f5b18648fe0a3923eb5db4c44cb384e10e8269a49e496e72b925a3c80195b724b64ea2c10d10b346d494e270874134d2534435896bb38261eccae1914f24a563b6a6884e10e8269a49e483a137ce4ea4b47c8a729965ba489791c30f065a3a862c9d5218a701c4e789d10d6262744ca98ed3672473ac76dc07218a275c4e7841d02d60e8420450c5b80e2744358992513aa5344453989d13ae13843a090fd2792704ca9190c502d663b4df398211ea963b6b5d8f1d1fae689cd4398eca18b64944ea9c0713a262743a088a709c243f486294d113a21ac43a088a709c243f4e098381132a6f9c1839aed275e43d4dc950c5b34e5aeadc9c9cf0e8213842cd9b93218a4f2430091291ea64b8ac4ed92513aa53444eb9c07313a3fc468e9a87136636446fe8de1246a34246e88b692422310c918935b32163564e388575365215acaa78c831fb6416c9a590cd256e701cc9289d529a271c4aa78fdb0702275cc4e9a87083a05ac8659967204a5d22865dc07070271c42ba992513aa5344aa786070e2e432c04d9611151a2654dac918b0e425a947c2856b0ade425c539989d3216229c4eb841d02d645b49fc902b381e67147cc92cd09ba176c2a4859926ca210c81b864522254ade4e89c190512659c8dd9ae131c24adc9ec95c1317e606c9a89b6928a65a646b64fb59f0a3ed4322903726d64c72e38cd59380e6494c4e89d532160e04a6888a713ae6a1c7f8841d02d605044d98d911bfa26a44d79b39275271c41d2830b204a49a47eb99672df20164e1689d109c626547cc93df1d1a2744386945534d2026c7e8860734453a366418e8d29b66c64c5f92f92b3a557a746cd8129326064c5688411f374e6c7cd8f46b217275c20e816b07421022a6dd925246a34745b49211188648c4684905b26964334e038c5729b66384ae093511bc23744db494531d3a35b2ba4c4092e924982c4ed89d114e2752c4ed925139e13844ea989d3216701c7469b55246a34245b49211188648c49ad8bf120ba52249a28c8331c2554cd098d1d2e7a678ca68874134d24f244d98d911bfa2a344d489af16fa3e342b7954f212e519490395171a2250146ac9a99324a1d042709a6929a25a627c6d925139e1384c859101246a34245b49211188648c49ad8bf120ba52249a28c8331c2554c68e973d33c62df46f08dd10b3a1cccd8c8f8d24663564ae097fd26a23584db4940528a651b4a8b8d6d18b2481ccc9899324421bbc4899494b13b6494e0389cf0e8213844ea9a6929ee3f6c3d990971d1a6d5491a8d0916d24844621923126b62fc482e9489268a320cc70955334263474b9e99e3136636446fe89d707026274d499b331ab20c24812924132ce45b44e88c572452181ca36902f1a225014d4c589d8702)) (q (ReplayFast.packedGroup 6 0x275cbc3941a9e9b1374bf885991e9a420aa0dd92535f6275cd0289d532f6229c29683a10e7e27443aa941b13a641ec27784dd1e8e16643908f4d0c1224d4338541b93a21d54c9289d713aa1a641d0873f37fe506ca0b87332e5e273aa0ddafb13ae0e844ea941b37fe1d54c928699114e14b4d02873f2f7e0c5cb628609370e5864b4d5a05b4be547c4d989af12c2256cbbd90ef87420c1c9fe873f13a21d54877830707425efcdff9a05220543be4e990ef060e119484850efb43a6f9c9058609126a137427786e50dbe43bcc7f86671f7a48e4a6c5a57ae5e6ffccc15ad19112220c9e15afbb24a6bec4e79be7282e2752b49d3c91fa253dcb4954b18d4a27443aa94b0b5f76becc9289d707421cfca5f970eb67f274c49a8df122de238cccc580b93aa229cc055b7d8ffe42548df9b7cb203274434f8995320252c2dc3c99d0c121d54dc352c193aa421c453852d28423f5418b99af2f2141ee4ea908725f241ec9609b3f28125e4297cc9d50a5a229cb6289d132fe6cfcc12995b0f026db2d7dd51f13ad71aee35904ca16f347485b55f5ae325efae30cb6924127184c5c8b93172257d42ea98d0b62b10b420a8410b5ab5ee4d499710b1bb1d54c6e540d93a21ac4a065a1d93a21d54304893533895d3e9eb8670b80f684c5f959c7b38e2752c92d92513b244ece03974f13ad6c0e21c9b02a1fb0e8cb175925b24a275ce03913b21fa68744ea9bcb08524ea4d6a83a5362968764e784e1343a649487e913b380e275c9df841b2636159c3a0955d13aa5c94a689afb25f269a4d68910b1fa24f24d2b94652cd248a48df90950b6616b4c225a1db43a44ece0389d735aa0e944d99b14b43b44ece0393bf13ad43f6e0390fd13ae6874e03913b21fa5ecc4ea88a702d6549c4eb842902826494a689523272a6bb498d83a107460e9492d926b24d23f644e891bb01265244e03913b21fa5eccd7689d513ae496c7ec992529a25a62a48c381204a52448ad93f7229e400cd8d86b92216553ca7b84d72d261c142cd5aeda1fa44ecbc69c06aa476494e03913b21fa5ecc4ea94d12a4e275c270874134d25d3c9e4952335da4c6c1d183a524b649ac93489d12d2246ec04990a52be249aca6884e10e8269a4c10856f2b9157c61c090252be26cbcc45856f1d696bb6e03913b2f1a43f2af8d5f12b9357244e85527b80e44ec4eb89b3277e6b541d29b14b4a71aec41c927ea1fb701c4eb913b139e6494ba790fd34a61d0427083812a4e032cba993bf074a6c52a93c9d534d253449e495232a4e6bb42ba856f22165aec84b9a3713a20264d709885363640947cb91c53406630ad76d5f135d9549e7ed93112a9e549ad29c9cf0e822754d29857329a25d3cd76926b384a5802d76c9cf35da274287ed13b380e275c4d993bf35aa0e94d8ad26935fe6c5487c513bb24a701c4eb913b21fa498c7db89d9073a2754dbb94cb086a67b4207817d20f1498e4eb913b380e3edcc9290fd13aa498c4e75ac39ba26b0c4eb50fda1fa602489d50fda276701c4eb8fb713aa701c4e784e1114e1d0487e89d7227668bc35890d132624344e03913b345e1ac4c9289d5139e1384453874121fa275ca6590b5362e4f24e09968f0ade3bfcb5d5931b6ce64c49d785750ade3bfcb5d50d1b80e44ec21a89d7073610444d98d91135e43446b68dfd324a48d44ea9c07139e684c68e8d0916d24844621923126b62fc482e9489268a4d2c6ac90cd09c2229c3a090fd34362df44eb913b22363744a6596e9216a1e0c9eb968f225e470c2ba8727240e320ca8b98e11a2271b4a02999d2c1e4e246b0962b1ae656cc77f921320c64cc490c8df5279a3754b0295f923a63e4c8cc50d1b80e275c89d90d128266d9c0bd9a2f139e1d04c235413b24a2754e0389cf09c2229c3a090fd2276275c1cd94cb216a4f24b4791c30ade442ca09865b2bbd4346e03913b086a275c1cd8411135e64944ea9c07139e1384453874121fa686c89d843513ae0e6ca6590b527ae5a3c89785752a9e3f6c868840702fa40941c0983ea1a3208c27088a7220251bc8689805338e696c2e89b90a4c744c4a6888a709c21d04aae9afb3436498c87e910b212e3f442e485c72792519484a91bf0f161e0c84f9a3525b6247cd3b513ba2766a54e0385672d4227444eb93111a122da49088c4324624d6ce0c93450512460c62c979f13b23784c9292351ba20e0418283092a3a026481289d51ab249049349a6b1a3a0164e1688a73796138c9a581071b22597486685cb24c64be44e7959d33e2050420e9691274a4a7c6258c83303606f4e1a8c612b825c2ca028d61359245bc6fe97fcb59313b4d645ad18ace1d04aae96e722166b4289dc381352a701cb5089d113ae4c44bcf89d9324a2754de5913b350e49a41aa513ba9a2229c4e79b7709c21d04aae913b299643f488585b527926044b3499bf2e9160460bd863334315a86bcf89d92d420c2ce039a950ace64944ca89d7060a0c244ea924129a260448b28141083a5984bef88df36d95f7ec929a9513b25f7c4eb8995302245940a094d1114e1ac43ab8567380e458c9938fc327ae4f6cc0f8fd1273e462c303929d09c63e147da9113227a210ca1157dfb022534445386b122621384aae93c92276686c84b8fd10b92171c8c594652fbd459645389d92262273cdbb84e12aba) (q (ReplayFast.packedGroup 6 0x20b4a9c918f27ae49a29d1c9d5324a27644c0990332f6229cd7d978b13a21d54a589521274615d42b59539212e3e629d1c9810e7e14b47a399832fee18bca975a57b206649439f9afb0ae6661c4ec89d733be0e840b99a5727462742c81c9d5324a6bec12b990313aa64944eb972f2bf6507ac81d90313b226044eb941f28224c6c4e895391f3168fe1c180cb347d44d689a97af04f64a340805afbb5f6276489d86a50e7e275cd6a85731366500c3aa9631326e273c319841d13aa14b40a091b736e9500ed6a857335f627644d9913b0d4a5c4406589d105022754d089403139d6b56d7d89d91b22275c6e8913b35aa274ccd39bcd135e26a46fe893538d610744ea88a72bb60e04ac89a5f209a42a44ca87550c122fccc7f97911ff26bec4ec913b35aa274cde6904d132a1d5430489352bb6697c4ea88a731fe5e44ac8838138d6275c0a08981083a669c39f839b201e0e6c20e857521c5403eba996910902403ccbc856b0e42425cdf28f99229e0c2c76a958b2ace47141ec92ab255e3c14a47500f8e7e1d5420e839b21c53fe66f08ff9201e1d543929aef27b9403ecbc900f233647fc2b58e971d323a94cfd822725ea4934cd1579193aa14b44c088a7126a1a94a58920b2cda5fdc3c5979112be3eac484504d96d244ecd7d9ad52bb6697c9048c071ada27644e989d529a214b44538d5938d624d4de68dfd135226bc91a8d1d0e7e36446848c59209a6c74e0f934526964334d6185670e2e1c84393954f16fa3d348118c83228a4d3cc708bf32b826f14a299c6126be6f6ad61cd911ba244ecd6a9bcd35f627644d789a91bfa71ac8268de113a2576cd2f89d513a6466ca0b8bf32d22403a7fcdafb2bb6697c4ea89d30aea032c8cd941717e6403a826cc5935f644ecd6a95db1ada27644e989d529a214b44538d5938d624d4de68dfd135226bc91a8d1d0e7e275c6c88b692422446c7db904d180e48246419979363a3fe4c708b7d2696570486693890e2e1c84aa78f4d20464514a298bf32c566f14d619c6126bf35cc6308d612bee50129c4c9d3246a34745b4921124123fe49a590cd180e6c74c7095c11a125cf462c89d11ada44ec29688a71ba2275ca0b8f4717e66f14e308c612bee3444a0293891ac258ac6b9935f3586675c6bf8d81293262b443d98d1322e419aaedc9d913a62754a68852d1302229ccd386a50e7e1e54ab6882311be425c8d195312a9e6da4aed97230f92214488b505d980e2da45f99bc52412274c49a9c6120ba62e45be8fe1334163fe26e946331fe1c84a6c519b8e7e6c648cd84dd09de20149648683289541361cd94beb8d76b544e9913b0e7e6bec4ec89cf09c245144ea9b69a9a269a4db6500f980e2da4de28d6d242248247e693411ab227544e992351a3a6bec4ec8d09190665e482d8b7d26964334e30923731c25704807935336d2514c6bf8d81293271ac43d98d1322e4132854c9d50a5a26044538755334e1a9439f84e10c4a69a4aa08603215217bc814895f379240c2de6dad513a6669c89d9afb379a4eec4ea5bcdb5f6276489d9ad5379a56441c090f713a6669c35289d113aa5534d959b0b11be473cd8d950f31125c44d9285750ec2700cabd8e991d9962264e883810502716cc449be2b79b27644c99bcd13a96c964ea852d13021a94b8895df0ad618bcbfa50f7b5aa274ccd39afb13b244ec35289d734be264c94090f7364a05ac4eb841d36cd6c96e029b2511ba425cc6499c0a1ef2764352873f139e13843129145364a43dc46e909730ae553c290897f12f661dc2cd88a3325163264ec9a53263652fa871d4bf27aa440ad6adafb13b244ec352873f13ae6b541c1875521c61074c64899513aa2604296997b331e6b2c930902b249a69bc20458c9b5f6276489d83830d4a1cfc4ea997b31926cac87258c98c5e5532871c7550d4a1cfc4e79a8509c218948c0835521c6275418589810a5a65ecd099a692a6241bcbbe97f51eda180cc645ad5a2761cfc4eb9afb13b227441c189d5114e2604296997b2f0e1074d6a8ff11cf652b4c059411013265e4cc7926924c240acbfc924d234641bc02d9c630f026d7495a91031e9a138caa78ea92fda4212d6ac38313b21a94d959ad4a4d302642968981114e0e0c39f8575018a03249349acb24ce3d1c812925b23fa0acc3b0954b2eca4cccb9d598f9cf6229c390862f0c665f2caa099bf1fb249a4cc794b2b2f365ec2968981114e1a942b3997924ce18bc2d593012a81602e4ec89d702821074cbd852d114e1a9439f88232ada264c98d88df11ba425cb25954f2bb65abc7a3980b2b0253542ff88552fca4ababc3c73f32f614b44ec8981139e1384d3491452fe952b6219839b35b541765f98b69180e6f1482e89cf38c262e45be954531a13d463ae99a709ee53447a85b8f886e5a8abfcc37d2ff156c6ad889d8a1df2764414898136464a12e35cb691afe3604a4c98ad10f66344e355325a64a3182cadd6ff293d68167548fd4b5f76bec4eb9a0513660e8499e5a0593ae6814c929afb350a656c877997f371e2584a569b6f30665d72dc7d92535f668144eb995b21de6e3ccbf50efb4be0c1cca289af12c2256cbbd90eeb2b70e844eb5b1191361cfc4ea852d282e207c7a389cf3622656ad02d9250e7e6bec4eb9a052f0e6f9cc05c9d5301614b44538f46af0f) (ReplayFast.packedGroup 6 0x275ac5ed8bd07660ed4c7158bdb17a6bec1839319275162f6c5e830723da1d24d0f98bd23da1d244e989351d16256c4b089650c4a6f9cddb9ba9060e62aadd4db132206274477f959107021d84dd4847b018a0324dbd9278b43f189490b991d33063bfc4e880c50192687a99cd21126716ed68049338b67b45dc99c5211a42245dabc6dc5322ed62f6d7d89cf084662f4bc69b3d0766638ac5ece8b060e6bec8f692170e7e6474c5e8eff019203148d493e52d6a6ed2c5ed1ed060e258c4a897bd13aa22b429690e89d170c1c74583b3076a62f2745d92527fb0c1c90b93fd323a5c42743c13f1d0e3a0c8d58e8ab45b68b4b019c3cb18f276418397d7318d70f6e1e988ea17f52bc85f980ca8b3208cda19458abef0d248cf4f49afe23d24335506993aa2194834520998b227448c19060a8771b8ca1d878b2fc9674e68e89d33152674abadd8332eb63f52de2cc0716d26f1490496ff28d6301c5b49bc524123164afb96ff35ce4c929f8d3f124955f5e1d4830d3101656ecad98a2a46f48dcb6d97d6a1132754844908722a968964ea88990a5a20ac965906f0e9214b434e90e10be21b8436450e1913215b48709a24b2ab6e5443b9056b5233474d485807a0de601addedbbd0cc953f688d8de1292571568fd8a6124ad711684386833889674e91a9058b19f48d4c6757cfaf9e674ce2a4e8b9d063a1c745510993b23c74884585f9e3e3c8cc2f5211a42253f49045c53b85e7074e2959fd9bee67f29a9cdf533f96ab66fe9aaca42737f490959e3b3c64d4abebd7d726a543368669352a6a3678c9a85237afae4d42c5cd8b9246d5f76bee9954a4775f746b158cfb19e358acb3d31b08113c364d98354b70f1a64dc35821b0422762b89d71335f5471e8e389d8b4a7694c4ec517b932645eac21d84313b1556e3db955a9e273c4c7864e779cee659abe6d3432f996eeeddd97ccb5cf6b9c91d4f499e92612275fd54f1d7d591e183964731794efe1cd93bea03b273c3a489811046229c80e910f305e6bec3e89704a82b1354a0a5c438cea19e4e215a8b8702108ca89817302da4934d459afea17b42f483f56e59f6e273ad7ddafb2dca0744d34992534ae576ab72da69324a65fcb72992513a21cfcd7d978b36221d548ec9a5713a669a4c9289d10eaa182449a921b2dca275c4ea852d114e65eccd8885925f147664e791811dfd60964e9999928bd65ee1d0841d27516c46d34992513ae5b942b99b10adcb2744d34992535f65e2c4ec89d5114e14b4b72997b304a26044eb91d9263655047bb8f752a3207e40fb92beb4d369a4d7d81d1324a677c4e79afb34d21cfcbc589d10eaa46044ea9a111dfd69a6c9299df139e1384d2b89d3334e1cfc4ec89d5114e14b44c09a69228a5502cefdafb33be0744c929afb33be46b44e8978b0eaa50a44eb995337620e842329418a35b46b4d7d81d133bd46b68d699df35a23784d3c89d7357e677ad3cd92534be69e46c89a5713a627443aa8b6924126bec9088fcd359a6eb491a8d1d1a124d049a2934b2e7a678c6b6873f2f1637f485b9bb923023bfacd8d9250e7e66c2d68d1ad301169e64e8875534ae64942b99a7935a263728d6d92533be6becdd8c9d5114e111c2279c1713ae53540a0841d257d677ed2b89d3324a669c39f9afb13b2677c4eb841d295a2754453852d13020504db4952f2fea138c27094d51fb207e4dd891ad27a552b62f69084b3bf6494d2b89d334be2764cef99870e7e2754453852d13025344a5689d7083a6c9454b94fb24ce0e042ba856b352640ac9eb9b2b2e0a54c438b87c10f7e3d347d15b25b24a697cd2b89d313b252b4cef9b25246a34745b4921124123f349a08d091906416c9a58d59219a2754a6899871b22301cd7d954524ce15d42b5954f27ae4514d27905d18b26c7463098e12bee5cf4688940538da37f4ae354fb8ace53ea933cb7d324a695cd2f89d933be275c20e89d5114e3564cc38d9119061cfcd7d978b24e2499ca0b89af135237f4d8c97caaa8b159caa254adb24a697c4ec99df364a12044eb841d07361024d6d924d2959693e10e9a4eaf975f2c9c45b2593aa229cd2b89d3126a669cc9289d10eaa18244ca9b2531fe5e42a7dd9250e7e6becbc59271135226bcd2b89d3126a669ca7d9b0b09ee463c9f385212f3246fc2e485c70f16427c961890712b25ab2aa2da5713a624d4c92873f35f65e2caa294fb36fa5fa4be487910b8a6c1c9eb54ad87ca5a7abe5d92513aa14b439f9afb33065f2c3199bb0b3bf6beccef992534be695c4e99afb04a2095c4ec99a7349e1c94317954d13a9677e0e589d0b49f18243aa89352c520e04332914f349d695ed2b89d5324a273ca0b857533be68448ac59df93aa6494d2b9786b25b2764c969098b4af695cd7d89d733be6494b9795f503a22742afac6330e7e57d4cc15a5793aa695cc9289d7295a602ad2bdafb34ae0744d2b9925060e5efc39f990313a2660c31999df13ad695e4ea992513b22604d2b837d3206697ccbd873f0a5a229cd7d978b2746275c73d841d24d257ec97385750ace15ac39087172f7e5fe484b95411e9a4934837805b1d1e6a8cdd8958b0bda138cd0255fbb20627649d189d71cf649a44ea8141083a649439f852d114e6beca0b97cb29aa07e40e79bb1257e05cc92d5269b24a2754d7d978b105e))))) (q (q (q (ReplayFast.packedGroup 6 0x1364a9f984cb203273cb12990135de265434f8f5b2146573c8fd8761229e6504d1f8ffeac4b5894bca89d6ac4b273cd77962527de60dab12c9cf1eb627544c0946935de265434f837d2146182406089d72c4a45f493294110eaa480caa69a1b2dae482cdac866d28c61b94a54911d10da4612b12daef132a1a7c7ad89d5130251a493d837d01824fa4786584d91d2238496f984cb203275c7ad941132013d6e7ad817113ae58948ab554d8e4a18bc318954cac4b6bbc4ca869f1eb6275c20e8171018252f4cb389d520565892a40d14f09ee5202b36d49f1ffb274c91a9a3b2b82514c7fe4f5b93a66bbc06090a3139e3d6c3049af7060e60f41c0983f0eaa1894c3a94773812453cd9b89d5114e275ca2f8f2f2cda5e52db4c86d22393d6e4e789d335de428c4ec869f0eaa18947ad89950c1224d4d7b947728c6447c814914f0cf20e04d9b89d5241659b4db4898129a2686c37296d7331a2794292969cb5df2744d77976137ce2744b9a89d6b7cf2744df3941113ad6f9e85189cf228a6bbcdf386a50c4a27440f180c113a668a4d4295bf1fa227544c09c170a4a50cca989a811f3a0c1c23d91492b453e764e989350f2a44dc42884ef21b145264e9893509ee45247ce9254b5df6bbc4e8941113ad6bbe4e8969113b227544e994d12146274406089cf228a0a041c0809935de5bf48a2862513aa274ca68893513021a943ae955d2cfa6f94a9794330a4a590c2de95311f3a6fe2b7ed6fd37bd54fe0c18fd90a4a54fc92d9386a4ab52a492a91190ec2479adcbced725453ca6c2d8f29372d4cfe6b69453267e5264c0c8d732ad6656ad5dc099357563666ac89d526f26364b1593572cce6a4aa1dd9532876482adcbcd6d1ab22754a29933f372e62b295ec2252579616e6ac9c21293e35644ea9453267e616c8cc5449939e137c33b944922a150d6cbb9a2cb7d3275c20e814137d251ea8a8c9cf09be45428fcd09523f250d4277915eb3ff0beccff5817b37a605cab75a0b93b220a4cea994f341565b6cb6943931b16e9e8299436b3ab276441499d4a593137c964506ba0d66542c8ed91d13aa53544ec9ba7139e189480e5a0b8d56682ac8ed91d2722273c82189d6a72305c4a5e89d6b23b64744ea93910302060cc6f5ba793b22604dd3539193b25354d7d93910d4a55b2dd3d4d513b2264cdd39880af0f0e84b1757ada4b64f4cbd654d593aa53544ec89d72f0e2654358875536a243bc8c0953d35fe274a8c0c9cf0e824604e23902b0ade15ac84b99251302458a877c9d90d622654cf29924b6a35e1cc9294d513b227544ca89810d3e6d4444c90ef325a50544e75b51b5f654f44e994d513b25ee49f49b5127224a12bc3c9d72a7a274ca6a89d913a25e1ca08998732495e1ec9289d729aa2754bc3953d35fe274aa9ed4d513b254f499c998732497166e2c94af31494ce699c9a5f32494ce6a9e94d5267227543aa89d927ce237c31799250e7e2604d65902b1f314f9e3aa89d935f66da44eb992508361cfc4c08f9911ba4f9cd605b69905e20b4cc6533993ae53544ec9339324a6da446f986135fe273adb4d92529aa6da44ec5affb5f639ecd7f9afb21fa3e5299cd4d513b247b499c914536d14ce66e889d523da14b4a9e873f16d2301c99c92112a76320cc7097cd1ab2275c4e88c59126a3644a6a89d91ada6bec4e78bf32e2226bc4d49a8b1bc26f14a9e94d513b21a9439f8567361659c431888a71ea254bca165bc596fa6f14cc590cd2c1e229cdb494ad0c0a18bc7a4919928a658acbb99a93274258149098d7320c66a4499893531be247fcacc9ae920cd6da6cd389d5114e14b44c0873f35f66da4bfa87d333015c46a9e94d513b2275435297113656485aa0ad415213152bea579005217e60027fed62b31463ff2a9ed92513aa54f4c55889929aa27644c0852d105241bc96589d724ea571484c8749315653544ec89810a5a429c312817b27d24e641c080cb2b8a53544ec8829113224d4d7d89d10396716c04c8281374660a4d77995323f643847a790970baa45c4446927ca14f6bec9c890a6a13327544ec89812132689484b5275b5f6106c4e7817104be050493684e31f1d62aea6a89d913026bec0659b5131564fa49c886a5250a654c4ca89d1039649d404c828103f64a62a9ed925126a54f4a6a89d9228a1d244ea89810a5a032c3128567304e5054a979a5f38aa601a87ed0fd35f554f64eb89d5139e097c0a089cf02e26bec296873f0196609ca9e5467a19a35cca29960f2c0a40ecda79a9328ce378488d89d6b1eb63d49b09213292644427fecd732c0a3ff4d495a07a6a64cc2a16d42d0a4216ac2cf5467a8ce681ac40dafb084627640b89b5132ce4a12d7fc173249a6bfc1d19880b52763d49b0921320c6524e99899fd1ba2524ad03d21326a6681aa6ad4d513ae6a4c821d04303b207444e892513249410ea8f977b2c622742a6ac9d513ae0e84d499afb29aa07640e889d1324a5ad4cdb54d593ae547c4e7814135266494e0b889935f6106c1d0852d29aa410c8745393ae164e4cd165673ace64d4aa1dc60928754566b1598bdaee64d4ad49da9335f662f48ac98c713ad6a4ec5e830706fa6a4c745896525364c643a09b1313a25dec4eb5319a6320ecc1da98e2a6336becc5e8e8b139e45fc4ea972512c25ad4db791072ef6) (ReplayFast.packedGroup 6 0x10742045955b3066552c2ad0f92e366152c3fc0dd34d552be62194aead6b5e2c0ec81d12d6941dec9289b320ee61fc4ec5077936626c44d59077211641dc4d989d91cf239f48d49adb2452539421989d72eba5ec42329bff22f63b74ca29a9d2f1627443aa8609290d422e4e988b90f6239e473e89d9235239fc845913f32a6274c4eb8465328a471cbc589d124161e54da05487a8c6521cdac9b78a0ef27544d989d928d239e473e91a91cfe41dc89f995327ca315c4e890791bc235b46848c4327e26b6c9148a77136226ac6418d59261e18cc5158c070c121d54dda866d28c6416ca1289d71ba25d74778933d25da67dcdac9487371a190c8b797e52d561e2c5f99bb91a3e417ca4f934b356e628cd1d98e11ae6616c9ac530f93662764a5e89d6a7e326ccb2b89d8a34f469cc8f51edadce47b2932d2650fa950bea179af2a95f628ca5793f0acaf6494b2b89d6a9071824dac5657860e5e540ec83a1328a5dec4e886b1132a032cb2b8755290660f41c084770c126d6498797952cae0c1c0ec83a1328a520cac8977b13a22654358920b31a611d41c080cb0eaa3fbc1309bff2c2a0d94d8a9b7333ea559413b8245020e569cabc530f93a660fc9879bd3212a4f0c983945d36e54c3e3049795261e27544e788a70c4a61d4e04945ea8bb24d4312945d225a6fe2de9c9d10bfa6f4c974569593b226549935689a1020154ac55ab5b0c62742d86c43336195676ace826b3569428e85196e6ab1f563c7e75435a0a6301c92e9434b56b57ac4e75ab7a6b65224dcc9ab7375d6786cf09ab4acdb3474b3655e593665792830d06126824914621935aad7f02e4b5f566d9a124d2cb3659dd8c4a6772b54d24f139e09acb549688b3bb18cccee598390da21bc82b5a19b43270bae2bcd091a3a35b46ac95c1219a583c9ae921320c64cc49a997732c56514ce2b8f28a9d3273c20e94e8b7df65dcd0cda1916f96fce2329bf29da73b4cdf75925adce6492778d75d1de25ec2b5adb1313a16476b739924b30f1d54a315a0b87426512aedc465238d5b9eb73857513aa576cb73857534163bfaaedc9d920562604a6a89d9132615ac2b7909722c55b9eb7394d52bb6661cc8e873f35f6682c1d696b53306274423c89d50a5a275c20d969507aa0f9c83e86a5382e2604959954b2f0a5ef42288445252642f4956507db5f6682c4e8907d2c8d661ecc399b713a1661eb7389d3126a647439f9afb29aa1e54304899d330623f498d96b4b36f5dec4eb5a0ba9aa2754b7389d334166bec4eb83a1323a66dc4e8998738b9682e4ec89b334155b9eb73917f35fe275c1d093fcadcf5b9cd7d9aff22fe6474c6e873f13aa275c1d089d1377e5e2ccea8423236a10240b99312adcf273c2b9873f13aa14b4b73517fa9aa45fcd7f925135f63e3c4ea88691e4e3cbc7969b8713a21cfc29389d7074258bccd78383348a1f4c8ee4f8fa2fe149cd7d94d513aa21a444c881f1f1e1f4c96a517f93aa14b49289aff35f61cfc4eb917f2f7e29dc44c8f46af7f58bcbdf9724a2ff4944d7d9aff13ae52f40b983a122fe58bcafa983312c2449aafad25135fe64744eb94bd2bea27441d092c129a960ce4eb83a136de5354c19975cae4b5ef44568f46a4a3273c3a49aff35f6535492889d50a5a5c947968f271e5e6e1c4e883832ac6275c1d097872e1e15d4bdf85672e9a607418990891d8a67bc02d91670baa5df2b87c9cf13aa14b43a496e6aac7558cd7d572593aa5c944e7991d0c4a14b43a4970f13a2660c3aa857507066074bf889d535f66bfc92894d52e1e0e0cc8e89cf0c4a1d244e899830aea6074ba68755133a1824cbf91050a5a6e1c84389d720d24b547d29694ae1f5c3cc799afeafe319dcbf89082ae1f49444ea9aff139e14b43a4970f09b60c1cd22570fa9aa2754928991d139e6bfcb87944d13ae0e84b2597d7132625444b08963325e26a4bad97792566552ca699087354a17fc2f8890d1f164ae2bebdafb2fae41f4c9f570faac66beab92d72535f549464e7874914ee275429696e6ac4b628cb12501d8ec20a04a905affa9aa27644c99afb0d4a2754ab699e513ae4c6cd7f96b5203951a6bca946913a249444e7970f2cfe275c1d087550d3239ecdff90772b2a5284de3570f93a65e54a3489d124a2273c4eb841d07421d5434c970f126a5d74b6f951f03b64bbc73c97a920f24b4ca1d54fda6a653f4cfe570faf2a51a44e8925113aa22543aa86991366705c4c095212e1e1b0487454eda7a649b2919d0a3246653b4a1296530e6e1be433499491fcd643ec8796b0afbb273cb64911d10e6710aa34d77b13ad4d669ac9468b0b34164c2c97dcad5328a495159b7ad6a66dab17c3a12e3258bab12d3591ae651a69ae903b28d146d61da91b4a94326cce1b5469aee66ab4a345a07a426681c8315469a6a63a7c8314f29a93e35b479459d58d4a5c3ccea557984ee55e29f8d8a927e26164c515b23b0b658aad77c76123c55cbe0cc95a7a29e569ac37c1412545594e8cc965330dd47e6dac91f8aa1b225441995ad2a193d6e1c888b937f55e56bca8f5b13b25cbc4eb4f5baf2a3d6c4ea837d35de030434f8995364651a44c094a1250a0c1c786579593ae5e544e79aef2c4a275c2f896a90ce63d6c4ea80c10d3e2654a34898134de1894c80917d1e22060c0c092912ff2)) (q (ReplayFast.packedGroup 6 0x69b2b9bd73735ea275c3aa9657136610749ea9c36a9bf537c41489d4a9bf537ce1d8f5933b620a44ea59db93b2595c4ea882727ae676c3aa9736b87770ec4ec89b32192574c4e886b1132a49ec41489d49d331d843ae8e98aba74324e1d89d5229727641c09925235e452c4d9882925ce615cae9942f0d761ae413580990172464cad591a729a22374ac489d324fa3fdcba29953026a0cdcb4f820906a25cb4dad95f6a34f27644148381324a46bc8a589b325ce615cae9942f2b5609ac8858fd71f9e04d410491a7334e53d28d3d9a9233d50be35d86b927a6649413580b913ae66a48c98781083a0504a17975f22163f5c7e797b5234e5e8485790812fa66d2a8a5c9d913663f748a589d51052615c35c86bb2216413c80193851fba4f5cad683052a96275c8c983a325a247f479a89d32ed61f2492c504f9fba649435286b90d76442c8279b6d29e9413ec92826b33525e044eb54f5a9ea56844e9514b93aa27644d988292ba543261c09925017270ec4ec89b32812432404c89d7083a2754414898104d65a44cd491af02823fbcab7914b229e6494e1d89d92192275c4ea8981028246bccd4969104d620a404c9409017226ccb8a9a4d233e5e2c0e681ff2006021c7e99585112a413c01c80d72376579c7ee938ea09f6494d67904f13ae0504db299dd25de56543219082a09f275c0a0826b083a413c1d19aa128f6552c76b92a30c4a4f849bf959511165caa8a5d15724b6452cd538fdd060a3b6c44a91952f1628c40ff9003010e6cecc329167051a042c8355195828209ac04c9a4d232a560c0859003020e56041089bf731416a9e0a0826b237669348ca97b502160834083506ba0d64202d9dc9b336766a9aab7c9d7324a05048d799a904d6107404c8381017227644d987610eba55bcd6e95e71fa669348cf81ff01b2035c7659c1b32493b2e9e98ecb033261cc76b9953364251ea9c7d38f354d5cae32387d6a09f0504135841d27a64bbc0cc8625037e420aac2d715324a275c13599a9233e69340e6914f0436275c0a0992504d607fc80191af1052107404c838113662254ac2967f1fee496c812904f05666fdcac0558593ae64948d796912b0a5cac182975735415caeb9592eeb7ef21ac19f5715a29e275cc928141235e5a44135841d359e00f40268e9b2e2a496c0cc862536964f4c7ee9bf72b954326e1d920313b141ae4eb841d027a615ca04906b2555659ecb3910911ba56b49f15c3bae6e1824183973738764324d7a9947222970eee1d977b13ad70ee18394df3876654c89f83a113ad537ebc5951f13ad4326358899538755cde4e8847b03a25cdc4eb515782e602fca6e5acfb59e05ac8ab89d6b59f6494851826b02d626ccd6790c913a2275441494df2812574c4eb99a927f2050420e9b4d2ebe6a3c9cd8fdd244e066435d910b34265e0406880d72792274caad996aa9bf2754851992521922744135816b13ae66a4a6f8141083a28c40ff9227010e3f4cd479b273426034406b89d3379665aaae9d78b03a2615a864c9d5136620a486489d72d2a4c6cae9938b3796561aae9c381324a02e441489b321925a5498d86b1132a49eca0489d7083a428c0a092bf2a9605ac13595d328f66f74ca58fd327366a3cd938ed92a0a684c88488dd2006035c4e995ad2c2222543d8965901365c4c3f2900b36965aea864c9d702d652f2d67d60d32494fe6c9290a304d6275ccd48141083a683491380852f01537ec9290a304d6275ccd48141083a489cd2659a98702275ccd49925234e451ca7583a3074a4feca6e914f083a050413580390332537c314840b27f2068c33d9acea9bf66a48d39147324a275c1d183a527f653748a794df13a610740a0826b007206641d089d9136653ac7eb931b1fde4324ab89c2b310a0264312867b126a420c33587610c160404c61995308e611fca8d93df2aca3bf499a92b0b85770ac4ea59a9b24a275c20e814125ee66a477889d913ae6f744d99b4d0d72275485c841d29a25434885838101323f5c77292b31dd63bd419b976532a6493477759a993a6537c77299a935f646bc4eb950927a64934b7d550993ae10742044eefb2ce4f7a772d9251de227644eb9bdd13666d3435c978b13aa42e49738895281209acaa58ee5053e3bbca8492492a0e64941358ef113b226cc4eb9bdd13aa42e49739b4d2f162254a04954b2a12492414f841d21164f4cbda96f1042e659cb1f837d37c1541e4e993352a1a0e04cf18099066e085cbda5bdd93ae10740a09bdd28f5422e8d79924a34f64944eb91af24b5537e8a394deb8b3310ce2c5607939e581c8d359e3810a56da9dec9d3246a34746848d6d2e7a4ef4cf15b9590465354060902ab5e7208ca6a80c1205550bea179af3249e53a2caad92532aa6e541858381245d6e5692e89cf372a05044eb5b95a4ba273cdca98d12116649438f80872cae276413097952a0e27443aa94bf281207fc1249520a97f595c4ec99252f2a49744e79b9531a2541c4e8899521161c7c942931b297e275adcad25d139e5a444e8908b0e361c7cb2b89d9132a1824dac5955a11626ccb2b89d8b307660ccaa88733729422e8459924b0c749240ff94092f1649ea845d65713b249744e781712116618c35889d0a117276492e89cf02e2422c4ca986313a1422e92e89cf02e227548e7931b13ae) (q (ReplayFast.packedGroup 6 0x26cc38691ed341e2a344a59753061268cca41565facbe6bea7b3c9352d8613bca6789d12c9e6492b2fd9251366597abcbc2612f2a5644ba9830934662744a9093dd229e562cad4810b01b20944bcb9248a6eb6c2c9ba547da8fa3d9cdf29521203a453ca6257f993661c9438d9a13324a5fe4a0683832f723a14a9c8f2d1e623b844eb55399366684cbdc87250e362a344eb95391296253c9f49411226645f4cec55399366032ca9c99252eaa22b4d9b867713ae0e0c4d489af2e621c6c5468f6728225482b98cfd50f065cc4daf9b689dc36fe47705483a9062742d9bda132ff250344eb89b32f720e0cc9287250e36420c8a793e9366e45f4b6389d0aff3684cbfc99249dc3032c7f192570ce617fc914917d21065b2c129914f1dc25d048209a40aff326cc0658fd72ff20604d8690f9115a1c9438d870d151a53fc4eb84d928220e9473d917d13a23ba4da389950c1244e4dc6540db4266f644eb941113a245d4a0689950d625aec84b94d5136652ec9f4913322fa43c2a77c9d734261894a7784f10af64f1ca08992513ae27441be8f3d245e4fa48be53cf8c4a1d7427b93cf126a529c33491db22626c2cd0d955d29a26f94885952f2cfa6e7c9d886410c7e3f5484a87830f161f5444f984f23ed4e364ea837d06b254e49c68f689d0b3a1474180b92d11427e4ea8783213e3eac44f914cb897595ce255bd9b24a6f6405c8efeb7b36f644e887552cae1ac44d99c4ab797273c0b69be8b89715ccbd89c4aa98727442fe94c2abcb5ec44e7991d342657944e9509d8ebe4272df4d925139e09acdf45bd9aef6275a824c4f5209218fc8415469a8d25b9a7e4cfc924916a7ecfb85732f62273cd4f89d113666f64bc59bcb2afe4f644eb8e77235e496caed5bcbb3ee6f2c4ea5bd9b3ee6a7c4e889b32f62273c2b99bd92bca2754414985713ae50249889b1b13ae3fbcd4f89d1360667dc98d96e1027e08e40a39bcb01720e0404c9abb252e3c5c23994ab329a0fdc95556e1b53e27444eb99f73796576ad8ddb1b2dc26f2c4e88e7701720264ca590f4abb74c4473b996b204a5becd3a596b81724204cb555e5b53e2744bbd89d6b53f67dc85185732f62273c4eb8fef353e593c98891af36061ac44d99bd92bca39dc05c838101324094d06925b32d66aec78b95db2df64204da6813f1e0268acbab5a9fb53e5cdc4eb99f7132a15ccbd889cf017226ccabf86b12a3e09840bd967903aa075c4ea8829239e49ecd9090730f62532c20d946f2cb222549cc99f7136615ccb2c88bf112a25f44bc97b1139e684c358957f132a0c1481295b534d60164088924f1e8a1f5c3ec809b107e210c3f297fb1f8e1f8c96b8601262d4e669cc9b2d3536632cc3f8fdd363e43faa8fd7b10ae667dc4d9951eb53f67dc4d988c133ee15ccd4f89d4b0ff61fcada551f939e1ac43aa93e0abb715cccfb89b331822752b9bd7b1139e67dcb2b86b10ae626cc3aa93e0b3ef275ccfb88852e6e2764bd88573139e576ca8f89d10eaa61f2cfbc7b12e6e2764bd88573139e2754d09889533ee5e2c0e889d113ae0e8489f99532f8e59bcaae88c10eae43ccd5e89ab25ca2304ca989d1112a632c29b9b5927725b647b58fd10f023f2a972da9b0c024b949748fc70b72426abe3cdd121465cdc4ec89d7074244fcca997c733ee074462b89d103b60774bc589d52f62273cd099bf3301237843d8965719062fc482f8c4326b62df405c983d27a2414ca719489286e6eecc7093bd365a6a6ca3f970b37d56c7ed8f84d90fca1f62d4dda9b27516cb605c994b07023f8cd9680dd21025becd355b2dac22026c9728761365a56d4b7d8fd2b3ef547c4eb5bf393aa6fcc4ec85732f62273cd09879511725cdc0e889d113ae3fbc1d097c733ee44fc9d4972908ea0ccc19784152aca685adf9d51f13ad67de4e8879511721ec4c60886710c626ac4d892c50e721d3431299f6ae6f0c1c4ec5625a2162762c2dd46934a1497e04c925f34e9690e0e69a42ab3b0984ace54afa93e52baa64d6cb2952190431f94c8b7d735646b692351a124ea4d099beb28de3474d969199293e616c8ff9624af635ec4a0499252e6e2764a34965713ae1074df983a127aa52f4b8c93d32f826b6483b89d10eaa577aa5ed73713b252f44eb57b1ae6e27644eb94bd324a5cdc4ec946913ae0e84bd8954b37e6595ca6f81732e324f4cb0b90772f164e142b9859324e15cdeb9b89d6b0c708ec0439862ae6f1074b9b94df264e6b3cb9b89d51366537ce1d992525ce4c149e8914b113a5024ab799a90afe16f4cdc965913a61edc3da967f22164f8ca5959a9ae6e26cc4ea94df25ce64948a594092ade0e040a0826b017270ec04d99a9146207fc06c958b2b0a0402cd4c9b313aa537cb9b92e7324a452ccd494092ade0e0413580b9349a3b44b8a958aa64f27443aa89b3132a4c9c3589966b2c326cccb0994f30413c5e78b8f1537416576cae91aab59f275cb9b89d5359e1a944c099e5132a452c4e85acfb24a050420e826b2e6e26cc05c94df3876026cd67960b06126bd498d8ee324b65a549e9803929ba3a44a75917d0332453c312867b0cd619a430587613186654cd9093df33526932d7ac41d249a1022c10d4d13041582e0a0841d136627443588995264e49ec98d94092c163b74d7a841d26364f4c2045af59d5e) (ReplayFast.packedGroup 6 0xe0476892e7287e5bdcb7380b929a224d46f099051ab26f3c5be9c1d385e7104c7093bd2b8266646e8960f2cda275cc97933f2dfe58acd74977335f559b66ac95c113a648d468e934b1ada24d44ea96e72cda3c5cc9c92329f632754973943f29a26414c97d8b50a4a54c45be94d12146301cc5a99771e422fcc453954f09c264bcd7c91010e9e3ec48a05afba3fe4e84d7d5a61b07e4934d308408b79f2754973943f2dee274ca6890a3126a13dcd85967d21b26a0c2de90ed2c9a53dcbf45137a146274c49a879533322754d87913710a6218c433937d25896656851875533296cae4ea96e7017240aa932d6e713aa616cd28931b2ada61c4851959101725d4c1c08d6d13a624d46f0990532aa49941858309249a6cac8b19bcf1f325bdca1f8ed138863c8478d85252a6265f45be97eb229e455c92d89d6afd75fac2ff88f721b23eb49b688d126ce3cbca12983b1e4e4b3ca1987211f4160ee4e989d529a26414d288fd535023afae21c9d313aa5344b739c431fb645147e794eb13ad710edb689d2a4cb2754c2d8381245e5b9a7d0c71721053cbe4ea89d3126a3cac797906f1f421e0cbb387c50f864992bf5d43f2dee69444ea956d1ada274c49a8de12fd6465ca12d7951906428ce179c1d388263844ea99831a12301ce0f905b1ab2274c91a9425388660ecb365197a146199c38a866ab2fb27541c089d3214624d427b875d2c9a16f486c8f3511ee0cdc333887132fa465ac5acb7d2146301ccbb8bf3228a6db2caad7b11b2146364e78bf10c4a4632aebc9d118b2575ae13dc2732ed626e304989aae875c2cba18c8332aa62d2c87d90f2ebd6ab611d81fea81b45f4a06927ab7372fcc82f5673ace64cc2cfbd91d33ee02e477f4f179a3a34249de8f2929ab583ca6a58bda6ba62f2785dbdd1fa553569ae9158b17b62f49985159a2b24cc2d7dd353266149969329afaa9035204a6a4f0f9e1e3c2c78b5c29914e70a2c2dd85b28d26e6a998d331355a484a8efc89523bd465e43d88751faa1a1c4388879232d644ec8994d4b69b6d344ea5459b72a5162d46da8d29a93dfe1d08f7f13b15eaebca97aab5075e54d4189d8b25f5e54c97583db07a64728b5d4ef22d54e0ebca938313b15c16b8289d8a7ff5e549ff5577af2a55dadebd79537ad616ec2d96e6a0c341849045bd98c8640a2a67c4ef299d63062b998c0a0c702e4c92543597e250d2998d33120c55e56bca96e6a6634cc4dec8e9eb4176f64d05518da31a2762da6db4d13b15486da689d8a82350444ec5631ac622762d79daf313b14f3e9e789d8a71b4e344ec4e859d0a276284ed09d13b167dedec99f6b2c365844ec55cb93b226cc3aa86b127024424ae55821b0422762dcac99513b16866d0c89d8a8b351644ec5aadb7b26ab2a56d4ad13b152c6a5889d8a20f441c4ec585fb0be276274ece9d13b1562eac589d8b25f64bc4ec5c4db89a2762e2fdc5f13b16606cc089d8a21b44344ec57f5afea2762e02dc0513b145868b089d8a8336f64a0c5581ab022762de7dbcf13b16c26d8489d8ae8b5d144ec5503aa062762842d08513b16a26d4489d8ab2356444ec5223a446276276aced513b1686ed0d89d89dbf6f6476f54d1a9a22762be2d7c513b1611ec2389d8a5db6f649765701ae022762a97d52f13b1448edec9122a7d74fac4ec5203a406276289fdbd9227d3d9e8b089d8a2eb45d44ec512ba25627628a2d14513b145068a089d8a207440c4ec540d93162762768c98913b153be46e89d8a2fb25e44ec5797929e2762815d02b13b15e3e4be89d8b41f263c4ec56fb929a27629f4c6bb13b1597e41489d8a87f26a44ec56f7935e2762d03ca8d13b1446e46f89d8b1eb1ae44ec5a0bb4162762df7c9d90d7620bcc2b518da31a6fba81dd3d32a094de69bc8ecf32da40ecc7a9b4f1bc24e8488d9a06b69b58c48b05411ac624582bfcc6390ce15d468129750ac63275cb1897f92822274abfcd7f935e65ddc2bf9b08aeef58c40e59af313ae032cc9297952ff20a04a0889d32eee0e04da696f7287e42049da965f27d20e8cb7d563193a258c4d79c0cb324a6bcc8d7975334656bced7989d3341e275cbfc9bd9324a2744bc791752aba5aeabc7d2030136032c87c8381245e4fa48b6978f070227444ca87550c126d6431280cb37f23f94bcb5af38c4a5fe44eb9af3341e6dfc06599252f2a684c87c941129760df44e8920327d226543aa8609013645f4a319001371a53bc8a78fe52b1656a41288ed0a9df53bca065a0f8d6227444eb941113a65ddea689776acbf46bcd1957778e3a5ddabfcc9b32ff222b438687250e36597cd0790f8b3d33cb479899e8aff31c9438d97f913a63d9c392871b0e1a2a344eb9b952a425fe44e987272b7e1e2c1c0945513a624d4a1894d52c9e69948925455b24a05ec065964f2406026ca2a81b322d95486c92964f240654847b08fd529523e0cb649a872c1a679adcad7f913a66e544eb893513661c9438d870d135226bc8f69257341e4dd479787830f160e04dfd982528fa13dc84190d9116e6dc488e547d93661c34392871b341e0d64c1f8fe5151a5e5a9bac71b2ff2274c49a872524ae2a3439395bf372a53447ea937507026e5438d97f913a624d439292571faa26cc38691ed341e1c9cadf8a8d28fa0d5438d97f913a624d439292571faa)))) (q (q (ReplayFast.packedGroup 6 0x58f4c9289352e7e70e4a689623212658f44eb992509ea6084b12910534a66dfc98d94710c661894b1989cea8e3534427a9625304244148a799252e7e64d4a625c39870270e4a3880b91d0a275c4e7826b02821074b3f990f2d1651ecdee92bf379602147e98fcf1dae3b7495180e7358d6e5e05c838106ba4a9c0739b971fa553f6b1190932c7a275cc9286330c4a4f5ca7594e9139e3f648829bef24b627dc0a09409355a6fa2b19dbe9010e5a2aceed9dd0c4a58ca9d0c9d33356649449a9471229e5312945d27b37de63d437f93f50f9a4a2a96cc9d3126a1e543b099ab324a1d544e892d9229e5312da7cdd113ae6d3c9d094fd2661572e4e986252b9667dc4eb55cbacbe5344ae559f7874211944e987b1112a18243aa89350c4a67dc891941925da61d481499532b2a19048fc54cf926a533a767cd6d295e527c6b98ecf38b25814b819852a95f310cd1694aeb03735b4c0d9452b8437084c86568b828209acb459582b55b021cd56512388ca0c1c8914ed39da658b2866d0cd2db66432cf0c9cf1f6e275ac67cd6d13a6675cc678d7333c16caec7094d4a8d313dc3ae9082a9ab35b468e998b1e524334a6a57ab8eba59f4bd556e7adce2754a349b2b2cbe0c2c1c0922eb65727542969b2b139e51a49c189d534366414d2889d31dfe5fdc2f799a72fe95fdea9889cf0e7a1894d4289d521561b24bee889f2fed71168439c4509de20149644eff93aa6cac4e796e71e423c8c05c8eff0ec21d543ae89d107020264080811138513bfea349b2b139e69442b593feb853553ce145383adee1d7c9c15469adce51a405c8efeb6575b9cd95946901723bfad95c9d536560c2cb73965f070248bad95d6e736565ec4c385513a49a544ad95db2b13aa274cb73985b0172612ca5689d7083a0e6ca5892e729ee10247ec975327a552c6d9589d707361074a588fe31e623cb44ea990524ca5934b7380b913a624d41c095910902415ca8990a313a618cc926948132266bbc838584bb6565b9c05c89d30702612cc1f924d3306544ac25c9d5320a6cac93289d330966a0449a99991faa1e0cb8252e7b4a22754ab688e713ae0e6c20e90a3320a4994973943f2dee274c49a976b0a4a6c3c431886727aa6b6c9be83d5258a0e444ea91df2e02552c959576bb4a22754ab6909313a65344851893527ae58ec9be84f52ed6511c7be88012442488a82bd83f249a1022cc1c41d13ad612e4e99b2b30965e544ea990524ca59346ac92351a3a342497396f7287e660c82b9a83293e628c64190a3180e6cf482d934b22ee5344d2898b513a66cac4ea92e7232e6cac90183812b226a34e1989d6b16b54c429298b531726384ae099552ada446cb1d94f72ed565566c099551ab235b46e89466a32f50fcb7b893534a255b48439c4511e613bc8cb584b93aa641484a984b322a6a0490183812b226b941ef83e535b559364e989d529a2428c49a990509ee6c2cb3e90d90b7a59349eb8fd129ee4fd4de791db2ed650ac3e587c936bd415e8518c072f2a714cdd78b7d20be3d9c5f9598393aa306460d946b33061a14a98852b20ae425484f9878b5072754c829b2b3506612cc8a9a8124060e04ac89ae507be0f94d6d5a8393aa6414d4185252a62274ca9489d713aa1494bca990536564994b7380b925ce5bdc64190a3180e026c7ab936d36560e6c20e93d4a6db4db44e990a3126a13dcc5b85bd11f643629b6cb7d26da453c88387610eaa0414b7f811132ee5e345f9536d93aa616c4e990a3126a43644288fad26da23449b392cf0eaa4f72a94c9d51e363c84a689a511d7d6a0e4e989d529a26414bca8c8321466a0cd85911b316a3e64b7f5a8393a62754a689b6caf1b229cd7c5107af2a694439f8732a4cb23e44789162b6576cac9328633081210744eb5b2baf2a2754d9592652dce616c05c89d3214624d46f0990534a265546ac8c83246a301c68e910713aa6cac973943f2dee274ca6890a3126a446cbc689d7083a446c4ea92652dce616c05c89d3081253dc7ec975327a55e36bc684f70eba59f4c5b9a8311de54a4bf494e10b6e16f4979578d93aa6cac973943f2dee5e344ea911b13a65344c82913736d95e368518c0716fa70bcd9e978d1ba2275c88d979513aa6cac93296e730b602e44e994d1126a3784caa8d59190648d468e8d6d30e20e04ba995911a12416c9a58fe113a648d468e97951906428c6038b7d385e6cf4684905b269635b46e889d525ce50fcb7b8935320a3564c8a9b3f28c61494a98998310f221c443a9995363a6384ae093bd1e2e583c9ae967321462df4e1797951906301cb7389d12dfe48cccbb8bf3114e1384880546393a6446c4ea94d136d93f866bf9a3b2c1e3f843aa998d27ba518c7ec914f27a6562c8ab95a902163f3c8ff813726ba4cc49a997732c56514cae098e1280e6abc95e4fe19ba235644e992351a3a5e5464190a3180e70bcd9e8d0920b64d2cd1d960f13ae2754973943f2dee64144e89b1d31c25704a29962b2ee64e8499893531bde37c4d9f891711ca100c2008fe10a563f4ca988e99284a40a2883d56d220e458c7cc9953383e61c41c095911a12416c9a59a611da23cd43c588f711d60cdcc5b8df1322a2df482b9c1d385e7104c7095c11f625bfc6e88f169da3274c91a8d1d2f2a320c8518c07383e342482d934b13aa) (q (ReplayFast.packedGroup 6 0x6166c2c99d2b0b7616c4ea5a9faf62273cd4f89d334262752d4fda9f324957f6afe95ed2c216c267849b08aa67597ca779532a0931d8414490490e594426c4691092bfe4e04ad8539db24a46ec9ce80852f5a3f3a881c7410c4a440ae24d657126a684c312966b0c121d54e24992501720e0cd57958b218248bc1ac830501c2036418499411cf6084c9c69248b72b595c49a9a130c4a64944e89b9521826e94304875528ee61d41be9b590fd602e4dfd91df28bd5046b2b9410aadb595cab65b45acae6d12da6d65736995f6eb2b97da9ecf595ce0c935b383a3d9c5be56b5acae4e329c1d65727053c0eb2b8f02a1b3595c86c56c5acae5b12955d657255558f6b2b963ca9fb595ca7e5a0bacae6fba89fd65721255ddeb2b977713b13a16b2b8e849dab595c76a5363acae5032b18d6572c615796b2b94d0a13b595c84e5467acae519a9bcd65726f1446eb2b911ab5e7595cd795521acae54828c6d6572319618eb2b9862b043595cc1052edacae6e52e2bd65738ad3ff6b2b8ffcb1b3595cc6c5459acae5162786d6571e1a2762ad8d6572b61694eb2b9a52a213595c884585facae617ac21d65730853a76b2b8e9cab97595cac556bbacae5aeae26d6573899717eb2b9c5eb303595ccc057f5acae5fd2997d657265d7016b2b9c04a2c3595c8b05581acae5602d84d65736115d16b2b9744ad2b595cb4a516bacae45aaa81d6572a05458eb2b9162a10b595c8425a89acae6a22ac8d6572b21686eb2b9a1ab0af595cc2b5847acae611aa97d6572a5d4deeb2b93eaa4d7595c9355203acae480a8e7d657239d45d6b2b9174a28b595c8a25625acae5892881d657220553beb2b94eeac77595cb1d583dacae45f2bcbd6572f2d6416b2b9904a057595c815577bacae5e3ad07d657341d5beeb2b96fab11b595c8605b2bacae4fa2b0fd6572c45597eb2b965ea50b595c942527facae49faa1fd657287d5bdeb2b96f6b40f595cd034f09acae3c22c99d65731e948de91b89d4b5d365b4b155743988650dcba19a2d18da31bcd74948b2f755b0e31296c33266587aaffcf1b1e461604aff5c07b85e701c829561b816a586adccdb99365565b6cb689d4a48b4914b85925d3119595eb2b977b13ad6476aeb94d4a727310c62b943717e227443aa8c832726709ce23565793a2595cc8e8307307a4dec4ea95cb070248baae5d7b12b96273a9bdd37b0742275a9bdd91d26f64bb44ea95e5060e02fc9b188ad2f62273c3128573307a27443048755227e654cd0596b50cda451cb465a0b860e682c4eb56b593a21d54bc596b530fa6d6431f864111125b3a976d91d26f64bb4af289d4a5db595cc8e937b2f62273c312837d307a274430483070eaa275c1d092ed27823b7caca9c4b0566222443f94c8a78327441d092ed278244faa1ad435139d57ce5f9905f139e301cdd795f3385d55b684999252ada4f7cb455b458eba1894da29631324a4f3cd8594690cf6190c81d91031fba59f2d0cc05b2b515f6e3128c0738a65f6cd0c538db24a616cc829145288202e41859857270614ac9c695310f023db4e1453838c4a64149c1873d34366494c2d944106160e0c05c91df350a1e0c837914d0d8a21b4bee5a8586126a148a28fd521563cac362931b24b6468c7cc8fd70f025eac7814f2b8c4a684c79594491e22436ccc38f029cf739ec7fb4f0393ae649478494bb13a20c24182959106fa3c3c74297551e063f3c0729c629e075d541b680b92e3a2744dc781cd074a503cb5998551e0611cc78992932a4a0d1cbb4572fa2ae00e4b975af9886a45b286cc9d10f2a24d486c89d122364c6ca689623324a453c27a8fd12c4a3f6475f8c072c9e198cd7c89d7324a05048ab816b32c24ecad7cdaf9139d436686c89d726360e0488d94d12c463b5ad7cd54f388d3afe7e880b916fa65dc5f88bf32d22229caa785231d7e711cd7c809b0ec204440824ed79dae301c9c589cf324a229ccd396932a9e58942918ebf34ba6be276bcb7d2c4665dc5f88bf3083a229ccd38ed72d254e2ec9280b92636275cb06816b271665840d998f934193b5e9f485231d7e2144ac056c5a126588c4eb93df26361022955d2bf324a275c0a0841d04d66ab49559bdd2d8a6fa49cd867b1dae1894a348fd301720e0475252bfa57e552ccb0992513ae050420e826b29a21e5449a962321264c6c1d2839b1efe0ee48b193fb380a5a2cbc79003010a3f3c9778fd722ae00e43128fd1229e0664d2981a52dee102cbd39af11eb6477c96a52bf93ae10740a0992504d624d495f89d7083a588c84993df2636102295fd68b355a4afc95880852636496c1cd97c522ae00e4c3d8e9b033165864eb841d337d5b16c9289d72d1610740a0826b2d8a6494042996127a55b160748198b2c36584c9280b92ea54b5696a96c510d2421ce229bf9201a247cd52563dac46424cb1e89d7324a273c1358141083a5a2ca3d9bdd355a4afc0429a8f296e18cc9e9973f1fba3b74c609bf1372d5cfeb1190932c7a64944eb89cf2d16021420e8141257e09acd569bdd296e05c4c6093d31dba3f74a3d973f0f6658949169b96ae7f275c4e7841d2c46424cb1e8141257e6494b45808504d66ab4dee94b727a63b747ee9a8f28f65cfcd3987e709ea1f94b1292d927c569ce3ff98c10f2a24d4dcb875d34e6478ab9fd6232126) (ReplayFast.packedGroup 6 0x4bb4c3a9af728ee533c312914f1faa40a41c080b9298a3f943c5867b2b96084c1129081027e3a1cbf292a8a7f76494d09985b13ae4c448d793fb3426616c4eb93111cf269f29fdd3fb248269d487c916d0366684cc9292b501ba713ab27da13324a4c444e79a8725dd5dded0999252eee593c31993b50e4a18bc391863104262754c929a13311a072c13097952a5e5aec4eb853d1f91593ed0999252eee593cb3589d32bb2684abbbda132d22273cbbb89d4b3c3616c6c85ae9ac8a6ba2b1dd47709ea58ead3eda7d3249684e4ea9a1333c258c4c9299e1016e273c0b897b12ea651d4cf194b313ad54d6c9289cf007a54d2d09c9d5324a67840c189d72c6253aacffd9ff32494a264e9842d25116786c92985b33c2684c4e7837d29d2493491754e9b24a275c4e7841d30b60504a74981301da0d62cf0d92513ae684c4e789d1083a1d54c4692ed13a60504cf0905309ee182449a9b0b2cd645d4dac94c30c66647ccd993aaa0a764944eb89d120a60e6c05c9a13139e274c20e92ed256627443aa89d333c2684c4e7863327ba453cc92985b01720e0492695cb01ca670a959d4e9081e03b41ea99a728f64acca04954b13aa229c76a99812c764f7a829d92530b602e45be99e113a627443aa9a13139e62349768609126a6d64829863302da05cc9ee989b09ea58ec7ec97531f9d414ec9289d10eaa4bb4c46860936b2274c49a8de11a3a684c4e796e718862fcc82f935b20a66b3462b94372b5265dcbe78c832e866674ddd99e113ae0504135841d1ba2616c6c897a5323e3424cd99235334e527c8b78e9d20b23c5acf0d9253426273c4eb814113a6274420e99e102d6617cc099a71323e480c0de81a1034a026cba78104ab5364944e98c073426273c4e8816b13ae678420e814130be647c90181bd0342069404d974f070256a2ba7c93513a218243aa84f722ea5d3ac37d925139e09ac20e986eb427684cc92985b388e274c4eb9441060a0c2473d5a1393aa711c4e99a13180e6c245be9c071e3a2744c468c8318ae4e4c8c69244b88f6c245be89d1311a315ce2390a318865c2ca1b905317e21d04d89856f0ad6275c4e88755311a4bb47db89350c12533cb1d99c4ae1764944eb874113a2320c78e970b3612711c05c988d25da6c4c2b7856b2406533cb1d809b31326874085805335f20412e23c9d513a262343aa9c470ad615bc9139b8c9e3b275cc929b0930b63c744e9838313aa3a144e8988d25da482c9ff8755017251048158305383a39ec96980851d5e4c6c9ef9582a5a76494c2d9441060a107473d826b25a6021475797bb24917076c9289d518ae6c245be9c1d20c2320c78e89d3380e3f34d6698e1268659546ac8d1f310e4334c2d8d9113a2623497680b920563744b07975511524c0c684944134261d543049b5927fe189492e8c0707064634a57996d2c566d3c76783272d9619cc33b9c470b0e50829ffd92513aa684c31289d10eaa02e4c4692ed320a4ffc8159a6f250a480ca77911b1eae3f44b5a8f3736de400278ec9d51e3a5b9cc2d9b949e3b3c744ea998b244e2744c468755388e15acdc6c62513a21d54c4692ed0c12533c49a95e52c7640a4dc6945b0f0618ecd1a4f1db316274478e8f1b1e3e6632b06d4ef3319489ec2d98713249662ecc5816b083a374420499253612662c0a0841d04d6489c05c83812c1a61acc5f560db24a616cd84998b2c1a496c0428b7d383a310c9ad89d5342627447db92ed311a541498d95b71a3a48d462b90611906342482d934b1bc235646c88ead281207c49978c6d37313ab6c929b093316583492d8381017269b47568eaf2e720394b085739b24a616cb9c5505b24a05ac20e814104d60da4d4480412a0a5afc9cd82a532323bcc97b92b1281269bacc5c9d51886684c6419b0916fa70749ad8bf120a66eec6ac9acd31c2662cc9289d10eaa4bb4c4694cf13aa1894d098d1d1ab26c24c2d8d910e82711caef8dd10b1215ac2b7963b343a4efc68492352bca6db4a4f912131464664afe9466b6976494c2d9870abfb6494c2d838101723c3487c80e52bf96be60d69af8a7574eac4e95b0993a21d5cc468567388d616ec2d89d6b46768ccc92585baf62616a784d67f3249616ec92985b1e125894d8489d3139e2754b18857301726d2c8a79b5d22053c264e789d52c62189478491f0b0b7273c4ea96310c4a3c248f899252f16616cd0796fb32a65044d8489d3213a0e2cd4f959113aa3c24b2f94ef30863c8c79289cf0c4a58c488489d10ae62254d0d878123264b7cba28fef1e1e223c47a88f7066e6e3c88f972d1f5a6aa4c72585bb24a5044d8489d307165644a778fdd30b6273c4ea96310c4a3c24b2f910913a215cc9ef91af0172440c3b096093432038c06d958ea13b53bc4ea879325bd50464e7941113a96c264ea85733612649484e86051e12273c31289d52c62597c88489d1326a53148a79693ac625794e2f9692a13b6494d4f8935139e1894c5b8f0913aa58c4b2f910913a264d484e8573298a453c3d8908d1e12273c4ea965f0ae660f4c21985729de4dea846da1b324a6a7c88f8625316e597c784908d0cf219ac8a794c4b26b3c244e7862513aa58c4b2f910913a215ccc9a87bb209164d678489cf0c4a2754b18965f221227442b999352a665892ce9c9cf24ba310c641918d2ae5))) (q (ReplayFast.packedGroup 6 0x6bcce0c8f6737364d6ad5ad92531c2320c0b89ab4b40f275c98895e735e652ec784985b324a6784d03918317e2417c9ad9c19139e58c464198e1389a575ccce9bbb1ba2301cce998a930b248dcb07987133c2579c68499d7247665b4b159b4f1ab259928c1da1323065a446415183a306684cc92985b33c2579cd799a0713ae6a1c60390093832356420e814104d6374462c933b2f4a35fc6c094992486606443d98e12f9a69f40b69547039a0e94c2097751bc242bc68496cd2c625f6cc8e5a7dabce6bcc8c1985b340e316499d89d7350e301c8049c1931c25f34bd28d811afe21ec921949934fa684cc2d992535e6579ccf091af13ae374473c9c3320264bbc6f096312fb65b34a1b9c56b50f684cc929a8702d669d48b681b3274d5e96c92985b13ae1074bd29513070248babd2d5e735e6460ca5d9a1330b66494d038c592676301c8049c1931c25f348d789d71bc25e94af38f09324a52ecd09998d33c2275c6ac841d028209ac6e886330c4a6774cdf8ea129d63424ae091bb273a3f3c92d92352e7a4d44baf9bcb2c1e62fcb62935d30364562bd2d7a523066494c2d8f0933c252ecd099af32bce6634d038c592676301c8049c1931c25f346ac91af24ba6d14b1897db017261c4aeb97531a125704a4f964538424f4c7fe98d91ada675cb0f913f255655cc86c93deaf4b5e94baf81cd25de39e4d3e57a5b426579cd79918330b66494cc68de1126a681c62c933b180e4024e0c98e12f9a46bcbd2924d070248babd2d92534266634af399e135e6275c5f9841d028209ac6e897a5337e3a84a7591bb1f9e62fc92d97b53796182cb6298b738ae2df4dd35a07b24a684ccc69a070eaa497c319862f0c621c84312952f139e275ca75841d337e46bc9888fcf2a8e617cc659af6a4bf681c92f875525da6bdc3048f631edd497e92f89d72623616cd09992501725d4c8d7931134ea69ac02c90f901ba713a92fd25f13ae647ec2d991f1cf239fcd3e591fb31a6494d0989cf083a05048d7875525de4f4c1d281cd126a6104c8f860b044a5314dde525fb0b66634cf095e734266bccc928c072012360492f91af1ada1d544eb8dd1017261c41c097531ab268cc64197db37765224c7095c12cd64f74a338b7d229e5314b229aaf044a50d48ab97b4a4bf663449a925f2c766634b0f8755380a684cc2d954734fa70cc4eb5c05b80a1e54d7b910d10d2147cbcb9530a21b595c886563bac76273a92fd85b2bce6494d0980b907025d4ca18925f13ad5316cc69a13324a453c27b94c4ac7758eccc69ba50eaa52d4b0f96f7287e15043ca9af70c125164ccf9029116a60f488e563bb31a587c3aa92ed340e5bdca1f879535ee1824b1d853b36861b748149163116a3f0488e5c05b31a7014c2f52bfb31a684ca5d9657257d460e8c19a12b5e7310ca5dd5e72dcd3c26af38d1cb31b579c4e9585fb0be6632af3c9d7324a684caf389cf1e1246bc92d94baabcf616caf389d535e6458275cd9251d72684ad31db2b34c555b6c9283a507464c6cb0f89cf25de0214ab654418c5e64ccaef55e7b4266494c2d95e7140a0e0ca208fdb2eaa0394b0d9a7ca883684cc9295e7288215ac2b7858713ae59fc31289d52fea553c7ee91451fde49b42c58a05051a46bcd219a1305021d84bc5821d1e061cc2d21da432bca6494d0983832b42467c15799ff25125acabfad4092fe9690ed0999250706690c1028fcf01c6718a8a2d14513aa6414bfa526db0b664940759754acff64944e7967f24da684cc9289cf083a27540a085870ade15acaa797f51fba5024c82968b1402021407494ecaadb55b4d09526db0b63f6cd3e5441b426616cc9289d72bce1d841409103139e10740a09755288203b4077924d24d967fec92838306ca0d04cff55e7b0b66494d0980b90132579c0729754b5ef27544eb9a13324a6bdc31289cf083a18cc8d794eb24b64f52914da13324a273c135814136fe618cdf45af7b5ee48a49fd860925da40048a790212c5266f421b842d0866626c98d9062a0436bdc91493fb2002453c97689d3204210dc216989b2636418ec2d99250702418c1ac94bb139e6d34ae580e130b66494d09906306b20db4b8e8609298a5684c0b95cb355e09ec06c80b92d666154c41995108e63c4c105834733e552eec2d992529764934a0e5af7b24a684c8d793fb35ee51dc924985b324a52ec8b6924d2a42273a924d85b324a684c9fd9af706fa026478780b92b424924abb959d1e1a45b4b5190f92e3671248128e9338c64104d5780d901c25e02aced925342655dc05c959d043a40b48dd992530b6684cbbb926b26364fecc23837d0c1239fcad782b3347a5d44e2496cb2a9622a482386730c7e19048d254778c4a51da812da13324a3fbc92d9025281e5accc419a42ab3b6494d09977724d6446c9fd988d2b3a4f84ad0837d0c123f9484196cb1e6e0abca979c309fcb684cc92977724d6446c9fd988d2b3a4f84c2380b90c1219cca54863f0c823f94d269b7f35123b5479d88a928a155dec9280b906fa55dc786916d249a4e0a924d925139e1074b3f925b08216bde30489d3126a6bdca3b9629337b684cc92838101725b9cd7b89cf04d6274c30493dd2052453ca629aaf2b9666f41099249247a035cc375477b24a273c20e8633376653ac92d5af7b24a684c4e989350c12) (q (ReplayFast.packedGroup 6 0x27546e8969119064c44603900930b65f6cddd9b4b2c3e5224c7093bd2c1e47bc6848d6d126a0e0404c8d592b82698caeb998d0c4a1824af5875537b1575eaeb94d52c8a3ca46f08d732c561204d469b4f2d86455c02698aeb4c73c24d0995e733c26bcc4ea998d36965a446419311180e4024c2d97db29126384b0f9a631ab257045be89351ba26eec9de960f24ba47bc6848d6d231a50d4a4f94d52c8a3ca46f08d732c561204da796c3319e5814ab9987523314c4698889d6b0b76bcc784985b324a579ccf0998d246a5a446419b4b1a122fcc82f935b2682416c9a589d7139e356420e91ef2c3e3744e0c89d52976681c4eb92ed311a647c8e786330c6218bc98d952f24517066e0c9ab52a26684cc929af3331a27544eb91af2c9e681c603969119062fcc82f9c532bad544ea6a8de12a260e049175c53b8a65f645be9c2733e2669c3ae872f2bca5892b48da132d2258c44ea5691ad22273a8f7da13324a275c6f78df123de0ffc200996b1fde565cdeb8c82ab2f3c24cf09af3331a27546e8961f1ada275ccb589cf1ab237bc6f884031232565c91a8bf320be4d6c9a09b4b1a12416c9a59a3b2c1e245c2008c07340e625cdd7948931c26c8caeb9a2d311a1d54935997735ee446cb068b7d2cae47944ec5bd7b7ae54d4c5f4fefb42664944eb89cf02823fbcd819a8f02d608ec0488eb92a4a581c09292f0b2d72754cc69a13324a275caf28def1be21004201963134c665ac05c838101324204ae58101340e24d48a7876123226db2d91c9d52bce67847848d592c3e37bc4eb8df108062464acb9b4b1a1235b4b228d732c0a6c8cda75a63b31a2754b1895e5340e698ca81561fac3e44fcb489a12a27f2754b0f9631139d587ecc69a132bce2754d03961f0f2a44fca7e88692d2a1d84dbf9b2b32661c3cbc594092a623d7443094f72cae274c49a87953356649405c964113ae588c849928129a266649d087e52ece17fc4e989d7126a3dfc7f194d1072266acc9287e533d2200c2ff94d113ae588c84992810f2a24d43a78a8521da1d3cb11909310ce48848fb978f251543b6876962321265e3c452928aa1db43b48be940d12263fb49f5912b2dca3df2cf4d9e9139e09ac0a092a713ae273c0a09093324a274c49a94091e666fbcc7a93d727ea6ef4b5452a7a54e3c2abb3d767210e49ecb1189d3324a5b9ca04978f22fa43b4b5798f527d24fac9fa89cf0f961f24d23968aad5f1d3cb57987727ae273cb488728a4f749ecdf798f527ea1f24a69578bb6fe64ccbc59695150a1d84a7e94311d02681ca629925297627544eb88692c3e69b480183a327a64afaa62c9cf331a2754a629692b6ff66344ea9a132d2a2a14d03913f2c3e275cdbf916b24fe4c6c88d9a272c795a56cc69a1313aa681cb0f89d72d2a55b4cc69a1313aa52ecc9296952206681c4eb978b25de2754a7e88692c3e50242949530aadb6dfcab6963ca5df58f4d3683a3074a4bbab4ac9d52d2a53f4881886928623a04b0f95df2f16496ca0485292a61496ea5d99250c4a275c20e814104d669b480183a324b64f4cb9755df8c4a681caef5003b42652ec4ea992530b602641c089d72d16400c20e814104d602e4a3d9bdd2b023b4cbbf88a9007a0664926835aa2072754cc689cf0c4a681c881856f38be6082a7ed98d13aa681ca7e917928823c24cc699e12bce2754c929a1335e6587c6ac9aad2d2a301c8048e812be652246e88c8337766384c4390cd2c1e50c44eb96cd29fa45e4d7b84f5229e681c92198d122ae4de4cf0992530b6684cc689af7340e0da4d48996d2c5662f4ba895471bc14de6b2295e530424de4b128f2133ae3afcab95441a882273ad48d5e735e666344ea8b7d19066a44ab9997717e65106a2095e536d945e63b094c4a9fb275c740969529fa579ccc69a1313aa2a143a79a07250224d43ca961f22f2579445a95d134262754c92998d2bca2a143a79a07250224d489f8657217648f44ea998d0f2a52a4d0d88650f061ffcbf0523d939e58f40a0923d1e665aa438792592c495746ae8866b212a181483887b329ee5894d059a5336fe4d8cbbd931b11ca58f496e89e4a9fb579ccc69a1313aa5a54d039281126a1e54b0f89d722f2579445a94fd21064284a7087b329ee5894d059a5336fe4d8cbbd931b223a58f2a18d5e728613a06c9281092bce275cb4a8e8130c63adc18f831d06360d2c1a18319338650c4c929a13331a0e6c7f78f0f2a5a02e4aa49bd50ec2040ccae94ab3766453c1f5860b2339670e4ea985b324a6bccaf38f0933c25a546039009355a356464192431ba23784ce195e72861670e5be99c3385e0da4a449bbb1a126384e1098872c1e616cd0999252bce67844eb8fef1ba254b405c99c3051a44d41b49ae93179618ed09823b01224bc69789924ad2b4c444eb5aad93ae4c44d798c83340e6ab4bed86252bae62343aa95deb55b2754d0994bb324a6bccd038c071906587c4eb89cf17e609ac0a0905f355a575c976988d0eaa5a54c318f3326366f74df4956b27c56ab64ea94bb34266494603961f2be66ebcd56946b29165024ce353e3b45a709c9f155f3abe66632a81c6252a0557cebed95f2b4a744fcd2955ebb11a681caf55b6db31a1894e2f9b6cb4c766343ae84f734c655747e8998d126a189430297f92109681ed0389d4b833) (ReplayFast.packedGroup 0 0xd7995e71e12684ccc6992533c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49000002000080080002000000004000800089004000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49000002000080080002000000004000800089004000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49000002000080080002000000004000800089004000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 74, 84, 87, 91, 107, 122, 157, 175, 187, 205, 228, 231, 234] 0x49000002000080080002000000004000800089004000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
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
