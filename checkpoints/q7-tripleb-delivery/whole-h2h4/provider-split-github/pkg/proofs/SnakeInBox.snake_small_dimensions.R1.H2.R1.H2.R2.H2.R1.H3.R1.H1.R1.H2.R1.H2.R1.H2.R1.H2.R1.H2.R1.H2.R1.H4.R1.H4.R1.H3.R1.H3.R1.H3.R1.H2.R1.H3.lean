import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x12de54278)) (leaf 0x1b635c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x173ee02a0)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x14968b288)) (leaf 0x1d239c63867)) (.fork (leaf 0x16e27c4b893) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13ae6e4da)) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x2b7)) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc59893) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x15e6b5568)) (leaf 0x1da394668ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1d636c658c3) (leaf 0x11e635270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 35 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 55 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 43 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 39 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(start h 3 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 49 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 101 [97, 109, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13f84e)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18622c41803) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x15587a)) (leaf 0x5)) (.fork (leaf 0x1622b454831) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1478de)) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1762744d893) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1b232463889) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x14267d284)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16224446889) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822e45b839) (leaf 0x1338b6)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x14d86a)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f89d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xb9d6c236)) (.fork (leaf 0x1a233c64851) (leaf 0x125e44274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 60 0 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 41 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 104 [103, 100, 40] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13e8cc)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d439835) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x153876)) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x14d69328a)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ce33c648c7) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13e675282)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1626bd578)) (leaf 0x114a27)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb5d64234)) (.fork (leaf 0x3b8680cf1943184704e) (leaf 0x12263d272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 40 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 50 7 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩,⟨(low h 103 [104, 101, 99, 119, 71, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x137e684ce)) (leaf 0x1b235c6a859)) (.fork (leaf 0x19226444809) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x188f0a2ac)) (leaf 0x6a054)) (.fork (leaf 0x1762d4598a3) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x157ea8290)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1d633c668cb) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x145e84286)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x10e615428)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x16ced229c)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d88a)) (.fork (leaf 0x1b635c6a8d3) (leaf 0x129e4c276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 47 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 101 [102, 103, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 42 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 53 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 105 [106, 107, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12fe5827a)) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x152874)) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62b4558a3) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1458da)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca334648c5) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x13be704de)) (leaf 0x1b634c6585b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2bf)) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1616bb296)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11a804)) (.fork (leaf 0x1ba3346284d) (leaf 0x139842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 36 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 39 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(start h 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 50 5 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 102 [98, 110, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x136e664ca)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13224444809) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x185703604)) (leaf 0x5602c)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x148860)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1b234464889) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x143856)) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x12589a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x17e2ec5983b) (leaf 0x10d613266)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1696cb594)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd619431823) (leaf 0xbcd722e2)) (.fork (leaf 0x1c2344668c9) (leaf 0x13b8c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 38 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 60 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 52 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 104 [102, 100, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x133e6027c)) (leaf 0x1b235c69897)) (.fork (leaf 0xea1942a835) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x154878)) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x14fe9828c)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce35c638c3) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1428d4)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14224447889) (leaf 0x124818))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1722dc5a899) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1656c3298)) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb7d68236)) (.fork (leaf 0x1a233c66891) (leaf 0x13a8c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 37 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 51 6 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 104 [103, 102, 72] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1408d0)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19623445883) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x18c7112ae)) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x103e00260)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x15b6af292)) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x129822))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1d633c658c3) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x144858)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba16c2684b)) (.fork (leaf 0x1822fc5b89f) (leaf 0x110619268)))) (.fork (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1706d929e)) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1ae35469853) (leaf 0x12be50278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 62 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 48 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 101 [103, 97, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 54 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 105 [106, 107, 41] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13d8ca)) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x176ee62a2)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x149e8c288)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023e440879)) (.fork (leaf 0x1ca334628c3) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x13b66f4dc)) (leaf 0x1141d9)) (.fork (leaf 0x15a2744688b) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x2bb)) (leaf 0x14620c11803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x15eeb656a)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ba3346584d) (leaf 0x11f637270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 36 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 56 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 39 6 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(start h 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 49 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 102 [101, 110, 38] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13666527e)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x18624c41803) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x184f022aa)) (leaf 0x7)) (.fork (leaf 0x1622b448831) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x153ea028e)) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1b232462889) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x142e7e284)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc4c839) (leaf 0x10ce12266)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x168eca592)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c828))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbbd702de)) (.fork (leaf 0x1e234467891) (leaf 0x126e46274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 38 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 60 6 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 46 6 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 52 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 104 [103, 120, 72] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13365f27c)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d432855) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17def42a6)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x14685c)) (leaf 0x1d239c728a9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ae33c638c3) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13f677282)) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xde13c1780f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x109e0c416)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14c8e8)) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb6d66234)) (.fork (leaf 0x3b86f0d019e3286308e) (leaf 0x12363f272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 37 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 58 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 7 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1386694d0)) (leaf 0x1c23646b899)) (.fork (leaf 0x11e23445883) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1578fe)) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15a6ad292)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422744a88d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1d636c668cb) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x146685286)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x20230440841)) (.fork (leaf 0x17a2d45689d) (leaf 0x1348b8)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x14f8ee)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbfd782ee)) (.fork (leaf 0x1e635c6a8d3) (leaf 0x13c848))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 38 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 48 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 101 [102, 109, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 105 [106, 107, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x130e5a27a)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17a6ed2a4)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1d62b45588b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x14ce9228a)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644b889) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca35462845) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1418d2)) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13e2444788b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x161ebc576)) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb4d62234)) (.fork (leaf 0x3b86f0cf1943184704e) (leaf 0x12163b272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 36 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 57 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 44 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 50 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 103 [101, 99, 111, 119, 71, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1376674cc)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19224444809) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1568fc)) (leaf 0x5b036)) (.fork (leaf 0x16e2d459893) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x156ea6290)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (.fork (leaf 0x1d236464889) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x145683286)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1822f45d89d) (leaf 0x10de14266)))) (.fork (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x14e8ec)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbdd742e6)) (.fork (leaf 0x3a0380688ce19832048050) (leaf 0x128e4a276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 38 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 61 1 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 47 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 100 [108, 116, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 42 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 104 [103, 102, 100, 112, 72, 40] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1346614c0)) (leaf 0x1ae34c63897)) (.fork (leaf 0x12622c41803) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1816fb2a8)) (leaf 0x2023f470881)) (.fork (leaf 0x1822c4568a9) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x150e9a28c)) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b627c4e89b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce35c63847) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x141e7c284)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224447889) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc5a839) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x165ec4298)) (leaf 0x1f63cc698b3)) (.fork (leaf 0x14227c4e891) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb8d6a236)) (.fork (leaf 0x1c2344678c9) (leaf 0x125643274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 37 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 59 6 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 45 7 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 99 [107, 115, 35] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 51 7 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 104 [103, 100, 112] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13a66d4d8)) (leaf 0x1f23646b899)) (.fork (leaf 0x19623c45883) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x2b3)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x15deb4294)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1d633c6588b) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x148e8a288)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x110e1a268)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1508f0)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc53827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11e80c)) (.fork (leaf 0x1b635c698c3) (leaf 0x12ce52278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 39 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(start h 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 49 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 101 [103, 117, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 43 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(up h 105 [107, 109, 97] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x13d84a)) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x151872)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14968b514)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x13b66f280)) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x19a2444688b) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x2b9)) (leaf 0x12620c09803)) (.fork (leaf 0x1ea2d452835) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x15eeb6294)) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4d897) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb255d2b8)) (.fork (leaf 0x1d636c6588b) (leaf 0x11ee36270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 36 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 39 6 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(start h 4 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 49 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 101 [109, 117, 69] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13f8ce)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1558fa)) (leaf 0x85)) (.fork (leaf 0x1822c456831) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x15369f28e)) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1a232462889) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x14267d4f8)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a228448889) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc54839) (leaf 0x10c611266)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x168eca29a)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e821) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba56d236)) (.fork (leaf 0x1c234467891) (leaf 0x126645274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 60 1 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 46 5 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 41 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 52 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 104 [103, 112, 72] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x132e5e27c)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1538f6)) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2b45582d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x14d693524)) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22e44c889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ce35c648c7) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13ee76282)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13e23c4580f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14c868)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb6565234)) (.fork (leaf 0x3b86f0d019e3286304e) (leaf 0x122e3e272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 37 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 40 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 39] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13866927e)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1922a444809) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x15787e)) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x102dfe260)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1498e2)) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1d6334658c3) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x145e84506)) (leaf 0x1ea3a472865)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x134838)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x14f86e)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x12d82a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xbf57723a)) (.fork (leaf 0x1ae354698c3) (leaf 0x12a64d276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 101 [102, 97, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 42 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 105 [106, 107, 97] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13065927a)) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1528f4)) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec568ab) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x14c69128a)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe214427849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca354648c5) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x141852)) (leaf 0x1f636c6985b)) (.fork (leaf 0x15a2744680d) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x63e)) (leaf 0x1322240c809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x161ebc296)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb4561234)) (.fork (leaf 0x1de33c6388f) (leaf 0x1398c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 36 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 44 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(finish h)⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 50 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 103 [99, 119, 71] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13766727e)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15224444809) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x15687c)) (leaf 0x5702e)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1488e0)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (.fork (leaf 0x1d234464889) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x144e82286)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x10d613424)))) (.fork (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x14e86c)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbd5732e4)) (.fork (leaf 0x1e2344668c9) (leaf 0x128649276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 38 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 42 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 104 [102, 100, 120] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x133e604be)) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1548f8)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15069928c)) (leaf 0x1f63b4758ab)) (.fork (leaf 0x17627c4e89b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce35c678c7) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14167b284)) (leaf 0x1c23746689d)) (.fork (leaf 0x16224447889) (leaf 0x124898))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1656c3584)) (leaf 0x1f63dc798d3)) (.fork (leaf 0x14227c4e899) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb8569236)) (.fork (leaf 0x1a233c66851) (leaf 0x124e42274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 37 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 45 6 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 51 6 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 104 [103, 102, 40] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x13a66d280)) (leaf 0x1b235c64859)) (.fork (leaf 0x15623c45883) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x18ff1862e)) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc59893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x14a864)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1d636c678cb) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1448d8)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4c897) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x110619430)))) (.fork (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x150870)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xc157b2f4)) (.fork (leaf 0x1e636c6a8d3) (leaf 0x12c651278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 39 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 63 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 101 [103, 109, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 105 [106, 109, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x12f65727a)) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac2782f) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1776e72a2)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x149e8c516)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca354628c3) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x13be70280)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15a2744888d) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x2bd)) (leaf 0x18620c21803)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x14b866)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a824))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb355f2bc)) (.fork (leaf 0x1a23346284d) (leaf 0x11fe38270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 36 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 56 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 39 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(start h 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 102 [104, 98, 38] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x136e6627e)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1857032aa)) (leaf 0x87)) (.fork (leaf 0x1e22c456831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1546a128e)) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1d232462889) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x142e7e4fa)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1f22e45b839) (leaf 0x10ce12422)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1696cb29a)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbc5712e0)) (.fork (leaf 0x1a233c48851) (leaf 0x13b846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 38 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 60 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 46 7 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 41 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 52 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 104 [103, 72, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13365f4bc)) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1d42a835) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x17e6f52a6)) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1468dc)) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d893) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ce33c638c3) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x142854)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x164ec2298)) (leaf 0x1f63d4798b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12b826))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11b806)) (.fork (leaf 0x1a233c668c9) (leaf 0x13a844))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 37 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 58 7 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 51 5 (by decide))⟩,(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 104 [103, 102, 100] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x140850)) (leaf 0x1c23646b859)) (.fork (leaf 0x13623445883) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x18bf102ae)) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x15aeae292)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2844e88d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1d63346588b) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x146685508)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2744a815) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xba15426845)) (.fork (leaf 0x17a2b44e83d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x16fed829e)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xc05792f0)) (.fork (leaf 0x1ae35469893) (leaf 0x13c8c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 62 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 48 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 101 [102, 117, 69] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 42 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 54 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 105 [106, 107, 73] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13165b27a)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17aeee2a4)) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d62ec558a3) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x14ce92522)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ae33c648c7) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13de74282)) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xb613425843) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1626bd296)) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb5563234)) (.fork (leaf 0x3b86f0d019e3284704e) (leaf 0x121e3c272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 36 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 57 7 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 40 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 50 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 1 4 (by decide))⟩,⟨(low h 103 [104, 101, 111, 119, 71, 39] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x137e6827e)) (leaf 0x1b235c6a899)) (.fork (leaf 0x15226444809) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1887092ac)) (leaf 0x6704e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1576a7290)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17627c4d81b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x145683504)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x10de14426)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x16c6d129c)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11d80a)) (.fork (leaf 0x1131d1) (leaf 0x12964b276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 38 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 61 6 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 47 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 42 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 53 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(bitC h 39 1 3 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x134e624c2)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14622c41803) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x181efc2a8)) (leaf 0x20238460881)) (.fork (leaf 0x1e22c4568a9) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14785e)) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13e2744d81b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1a232463889) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x141e7c4f6)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14224446889) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x133836)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x165ec4586)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f89d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb956b236)) (.fork (leaf 0x1e2344678c9) (leaf 0x125643484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 37 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 59 7 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 100 [99, 104, 68] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 41 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 51 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 104 [103, 100, 120] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13ae6e280)) (leaf 0x1f23646b859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x2b5)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62dc598a3) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x15e6b5294)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb155b2b4)) (.fork (leaf 0x1d633c6584b) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x148e8a512)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x110e1a432)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1736df2a0)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a453889) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11e88c)) (.fork (leaf 0x1e636c6b8d3) (leaf 0x12d653278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 39 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(start h 2 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 49 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 101 [103, 117, 37] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 43 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 55 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(up h 105 [107, 109, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xb444db82cc95cf10342984ae591a6125c46a4ae386460c9c29f4a9988162a62570c29d08a52b7e220843b13cd2b7610c81a495b715ac0624ad984e214c256bc17b0a5d2b56397874095a71dcc080877495970bec5654ad18b1a0b5a567c4290b26108a566c4150a612b2e27f8ac9890a16b42444ac587d22b12563c8fb13fa23f2562c2e108e12abe1cd84fd155d2b0e27185a709cd2b060df857f03752afe42a8864957b22a44fd88aa956f245455b4abb86a214b255cc52f040e05ea554caa9123d2ade554891c956b15bc0884ab3852e0992558c52f040e05f2557caa3083d2ab627e8a8b139626ec4f34aab887a14fa554c91913fe246a551c40515452a9e1668595059d2a961a0833f13c52a8e20189e2954303242954a9f8576165415c4a9d937a279a54dc4270b72108254cc40913c52a5e0bf852e952b14ac0438205145d272e20f89cb08492a4e2968501068d2a464f6833705d20b92547c9ed05d20c241724a8d8732107a545c4270b5e1092544c0c30a552a1e29984e50b76138a542c3d907ae279a541c52f077e132c1e64a818336065c20f8a7f89fa14ca53ec45f08ca14fa53cc42d14f129ee0ce819f13c129e621789e694ef01bc03889e494eb0fcc1fb89e294e70f442974a7194da29be0cc819513c129b60a88a3494d7060c0c289e494d324ec4a54a3194621f52533ca310fa5299651887d094c728c43e74a6194621f3250bca170de1297e50b86ee94bb285c3764a5b942e1baa52cca170dd1285650a86e294af28543704a55942a1b7a529ca150db9294650a86da940f281c3624a4f940e1b0a526ca070d81292e50386be9493281c35e4a4794521ad2522ca130cc5290e50986609483284c32f4a3f9426197251eca1f0c81286650c8630947728643174a1b9436188a507ca1b0c41288e3098a23141e181251cca230c0128de1cd8482946b07240de4a338fce0e743f44a318f9227bc3e54a2f817e14aa516c5290632162c18b4a0b8c7218ec502c277009614c2503c6b913da1aea50ac6d70db22846295808905fa14b2506c6c70ad21b22504c6f30dea02a42954a178dca27d43734a278d4e1a942b1867c945701ac3484a2994521a843488a1d1452288450986a11456194c33186751452284c50f86a114561a8c344868b0cfa19c43308a270ca1287633385610cd128ae34886490ab6192a514ca291456284c3328a210cae28743238a190c6e285c5048a0d142228545038a051292251c2e34a05940a1752503ca070bc5285650a85ec942328442fd4a0d941a182a504ca090c35285e50b86289457284c5108a1f1432286c33c867b0cd2198c32986550c96190c31886231456283c50586030c0a17fc2f989a10be128ae30982c70c1d28a65098a21143e1a34347867d144a19d43318655144f190431c85570c75289633e86670aba19a2511ca230bde27a42f84a23941617ca509c65913e6196a510ca1f143a191250fca1f1442284c5078a0b0c2a185c30786030c0a17fc2f9899f0be1288650d8624943f28643194a1d943a286c50b8626943b286431a4a1b8c3a27c430f4a198c5627ac3164a179412284c30c4a09941a28243044a0d942228342fc4a11942a28442f54a15942a285c4a389450b89285e50285d2942b281c2f04a139412283c3034a09941a28242fb4a0d942228342f44a119422284c4a289430b85284e50285d09423281c2ef4a0f9412282c2fa4a09941a28242f34a0d941a283c4a189410b81283e50285ce941b281c2ee4a0b941217945058a0d127e24f42de4a0d940a172a505ca070bb128265048a0b128224fc2df4a0b940a1732504c5db140f14942eb4a058a421722501c0090b12002a500c0090b0e002a4ffc0090b0a002a4fec0090b06002a4fdc0090b02002a4fcc0090aea002a4fbc0050a9e001a4fac0050a9a001a4f9c0050a96001a4f8c0050a92001a4f7c0010a8e000a4f6c0010a8a000a4f5c0010a86000a4f4c0010a82000a4f3c5270a4614ea4f2c5250a4214e24f1c5230a4e14da4f0c5210a4a14d24efc00b0a3e00224eec00b0a3a00224edc5190015276628b800a93af0eb400349d58756001a4e9c3a9000d27461d38006939f0e9400349cd8746001a4e5c3a1000d27261cf8006938f0c1400349c58606001a4e1c301000d270617f8006937f0a4c00349bd8522001a4ddc28f000d26e61468006936f0a2c00349b584c6001a4d9c261000d26c612f8006935f097400349ad84b6001a4d5c259000d26a612b8006934f08f400149a58476000a4d1c2390005268611b8002933f08d4001499d800e08cc002499b800e08c40024999800e08bc0024997800e08b40024995800e08ac0024993800e08a400249918006089c000498f80060894000498d8006088c000498b8006088400049898006087c0004987800608740004985828a00124c1c143000926060a0800492ff04fc002497d825600024bdc129000125e604a800492ef024c0024975812200124b9c08f000925c6046800492df022c002496d80a200124b5c04f000925a6026800492cf01040024965807e00124b1c03d000925860028021000d257e002801f000d2576002801d000d256e002801b000d25660028019000d255e00080170005255600080150005254e00080130005254600080110005253e000800f00052536000800d0005) (q (ReplayFast.packedGroup 6 0x20d44234bc1906a2122518c79914612efe3cd8a30977b1dc43c24bbb8ee21e1a5dcc7490eb52cbe597873a976f2cbc39c4a418d2a2962527ca4f148219ba527c66b0d0529a64918a68949b24845344a579246249a52fc921124d2ed65da872494372ed43914b2f976a2cbc3934a5b94b61c2a5dacbb51436297c52b8a4d149e1b4a5daca5b0e1d2ece52d870c94d324945344aa9922e2aa2591c90716452d364828b4c958f23a45634bb191ce2b1a507c8e5141d2c9e4718a0e9477227451d4a0b9136282a55ec899157a2c9c4514abd957a22b259ec82514672ca44094a4b8fca292a529c7e314a529563f08a5496571f7452e4b2994c22ca459587db14661faa595cb2b0ff12ca6594880694631eac5184a678f52299a532c7a714c927e63d18a6294c32ebc53089f90f422cf43d849f993f21efa5d7c78b175b1ddc5d5c76316271d34596c73f14731cb4524c71914a328243824a598d562c62504cb251412296452886cb0d522922504ca090ded2c963498a3d8cd619fa51fc5ff147d2c862fe8a3e94d329a45908a3d12612c86590893894d329a45928a3d125d2c965908936958f2b1c47c8b2511e12b1e5638900941f283c47b8b2511dd283e56388fe947728ec59388a694772af44584a0b94162c9c4524a0b957a22ba525ca4b141628cc3f94a0b96562002525cb29101d294e5298a4b14661fc2525cb2b0ffd294e594880c94ab29545298a330fdd294e59587fc94ab2ca44054a5d94ba295451987ec94ab2cac3fd4a5d96522022518ca3114ba2cf43dc4a5d93f21f1a533ca6714ba2cf43db4a5d93f21f12532ca6514ba2cf43da4a5d93f21f0a531ca6314ba2cf43d94a5d93f21f0252dca5b14ba29343678a5494b7282437d4b199632296c5298a4b0d992c6650486f8947f28fc58c8a0b1476283c51c8b2c96170d54297835906b60d5c588839113ce093c1e78b0b16252c1e5128aef13c609445834ba993d22c1a578caf10a652e9e4f7813103ca04b25d2c9eb15652e8e25b84c5095928060e78a0103ee086a5d0c5290166159c05a4b9f869e14b25cec34b0a592e6e1a6852c97330d242964b97834a14c25cac9ef070527f64fe84d2972727dc1d74b91879a14ba5c7ca0104352e364f982949717103c2984b8993de04b25c3c3d30a5d2e161e7852e9707068c2984b81834e14c25bfc1a90a612df60d6853096f706ac2984b7993ea0c1a5bbc9e900452dd6062852a96e727f41064b71818214aa5b7c0b90a512db64f8804296d702bc2944b69816e14a25b3c9ed05c92d960bc852e96c70c642944b61862a14a25afc1810a5d2d760bb852e96b7138c2994b3189ca14ca501ca030a352d6626f8532943b139c2994a1989c214ca5a5c9eb04c929365268b4b0d5e1a9417186a696972d2c50c8691143a28643488b4b16b22cc4341866b147e2c645058a3b141e2cb451c85fd0aa217fa50ec67d0d0228745984b598cce01543344b5790f22b7c43d4b55816214a25a9c53309fe0cf457d4b51864a29e25a7c1e913c12cb659686109433286434c4b239646243a5a6cb2312192d2e50c869a9417282c31e4b19963219325a4c4c5095d2d1e47984cd11e92d1641b818710712d0e3b9835d0ee92d0643c843110f52cfe3b983610ee92cf63d78a130f592cee3c087830ee61dd43b485730ec12ce641b83db10712cde1a3852c966b12f45874b33818e14aa511c1c10af206ea523c1c703b6070a549c52d050e2a4a515c207013607c2512c309061a278a509c125070214b2510c0f701ea278250fc1df03c228a614382cc948706cc2188530948b05f42974a07861e0c444f14a1593d208fa50bc07d05ea14a2506c52d05f20d5c1a54b2f965e283450b8a15149e1b545038a45148628a450f8a2114261ad435286b70cce289451586690d4e0acc31d4a2b8c82195451586690d4e0b0c3254a2b8cc6194433086770d1228ac34e4a43948619c45238a270d0929165238a27148a1a2434f8a290d6d283650486fe965f1c4c3888b2f0e0228343814b2f949e1b4452b8a5f1437282437e4a4f949e286c50c869f165e29143454a1b8d66286434c86910d621a9c2b286a494332cbc3438685144a2cc6520866c965f29045218672948329045978b311432286c5968a229663282c31f4b2f9632193a596cb2d0c1a09543074b2d8a5e14ac307803b0c1927e63dd89f90f792cae3fa89f70fed2ca6401815510092c9e44f846f11412c9659288eb098623b2592c52911d608044764b2392162bdc4844a3d925628044964b219266280c49a4a45948619dc5228b191442194a521ca431642282c51e4b219632194258fc0810196031a58ec77302121dd258dc533154a2a6426f4b198c920a2432549718a5602fc4b880c2962f279c4f989e4962b14cc278832f09c92c4e1f2853e962314bc1e683d3049e2c2c4f383df0a7d2c2e1ee8b0a961f12bc2d884aa961b09bc1a24ad983a6072456c82bc96170f8c4f34b09897a12b24eac9d5139a11da583c299048a08fa582c2970532278a581c4bb09592c061dd83bf03792bfe23c85a908f52bf60c9819113c92bee29984df0b6e139257cc53309fa137a57bc4f3042214ca4dbc2d1136e2bd616e89e695e701840ef81be95e313bc2734aef87720ef44f14aed80ae01644f04aeb8a5e11bc0c04ae98a6210442d48412936f) (ReplayFast.packedGroup 6 0x26344c4832b151d31966328bd099ab33545a08530991f323c2954abd90fa3236646888b157933663948ae30e55335e39480db0e552d46394872b185e2d424e3c9c713cd335643c81b710f52e561c38b9499a720dc2be883899a30f045034cb58a56029c65a4a838a5e0e6c5414b6f8a522dbc2a98b68946f132c51b4ccf854609a41968cbe999b027404f89e09997260c4f24cc98a5a1d7c5a187690ef931c6294824918e12c7e58f852a998f033c05d4cc58a0214b2661c52d18b2270c54e4cc187fa10044f14cbf88020a145a54cbd89e231d259dc78316761d7c3b44cbb97da1222578c4fd15e132e64f08aed16ed2c6658c8c2313cd32de64588be996b081c5174caf89de32ba659c57716fd32c619e850109d132be29881d700922dfa656c37b166d32ae2778ca49947328c4f24ca986e209d415d4ca7866613d42744ca588ee166423e4ca393e2279a650c3991729327e0c7853c993b2dfc5be8045025e278264dc04716fd3266410852f107e210459c88111479325e0e6819b17f1325627f8b5895eb0b6c57a4c9385a2164416a4c918a520bcc25e8b60991f00ec12a852e96530a7c15e4b558a5201ec014809f16a92ece5378c06979f14ac04080cb16e92b362988acd171531966328bce957b319455e4a3f947e2eca4fccc0b13f1319e51f8c0b18ce2ca44164a55981629525d5ca3f18ce2eac3c94a539816294a504cc67147e28225daca3f176928ce51f8c0b18ce28ca591cc67147e302c5914b2d947e319c5964b13947e319c5894b3d98ce28fc6058b3d109d29766338a3f14b92ec66338a3f17561e32524ca3f18ce2922528ca3f18ce294252cca3f18ce2962527ca3f18ce293a51cca3f18ce28e43b54bb9976e2ee25a3cb4717612b1e5a38ac6941f2d1c5074b27968e2c9a5e9c8b317a52f464598bd0941731945054a3b98ca224c51d4c8d916622d2645c8b3116d322615082a513c5321e05180a513c132165698780990712cc25c853e990313bc5ad4b17906e2c5c41c4c7f8ee6041c3ba4c7d829e054c4f04c7b8a660cf42808b5898f31a9c17186a498ef199c14f866898eb2fb423d4c738716279a638c37516c131be6338a3f0e2e2922636c50f143931ae535813b16bd31a612682411429318e5548b4d156e318a5cccb990b422cda597c4bf1809296e1d884ac943712ec2584bb7947e2edc50d87151642296c5974a1b94362cba590cc2d0e0128fe3638a170d91319e6338a3f04962c82633c529164200bc51f4c65912e310c44a4c63925229a252dca5b17693186050820303e1317e02e8c069393027c62d49d393a627242104a8f93c60bec5474c5d8a1e13a262dc02516ed26864d0899f0599316616989ab0599315e299850116b5315616f82e10a7d2b362c78acc98a7279c12789b698a30b6c13d82d2989f08140f84ba585022e9254fc37504922a7a626c39b0919312e0538c49824e2ad24eac24f04a2279c4f182ed13a9311e0998b88988b14ac01b852b0412021c0528a2e971304f45c44c4383b211742984c41849e2a9a61fc02916ed2a9e1438aa6987b14b427f8b9e98770a1c1a94c398a0230de143841e986b1ca406c872a96331dcc1b18774944f08545c74a4f949e289c58c4c3382a6053c60d4c31903220aa617c72906421caa616c72901a61caa600cc010a5d30ae14189e2985322f44644c278726279a612c74b0ea5308e3b983650ee9270e5cd89c3166d30860af815913c1307e02e81d1037a054c0a78c1a983b03bc07889e09837038407189e0970b093c5c24c198232025c0884c17885226e420f4c158a020a1c54989c31735303e1aa8c0e973f14b41ab8b9e982701cc03a89e49823279c53c838f0855303e1ad853e981b21c44404c0b8fae2fbc3ec4beb806e2faa604c52f150a279c1c78b86980f07340de49b396c226cc5b14c05944a12aa601c0a70a5530061cd84cb170d2ffe52189e497fb0d644f34bfb86b22e325fcc1c10af606f254ec287084a272c54e82d297ef01740e681c097eb090c50a4bf385b609f41694bf183ea28aa56cc1d105b62b625f7c38d027214c25cfc2f9173d274623d89d108e92aee55d859b17352fb6249849513cd2e8629480cf00562e8256dc52b15b62a225a7c1e7169d2fae012805b01322dda5f4c36b01e62f9e1bd852c96d72dac2b68b5497cb032c06789e4966b0c2c59a4be3804e02ac5bb4be1872a2e525efc85b10dd2f7642d886a97b720ec4274b239652209a51ec815104d2cae40a882c93f327e45954b258ef21e32562c7790f252cb651c8764975f1d3c3b24a638e9e1daa524ca490e812826504872094c31c1c3904a5d94121c6a5d6c7070e352cf65198b3d107928ce5948a3310512ca65948bad14ba29843ef4b299652205a5d6cbad14c62ebc3d24bad97562eb43c74bab96262eac3bd4b1394722c4c3b34a3994722cb43a84a39949228e43a14a4994a229243984a519412294438e4a0994b2282438449fb88b627ec5624b1783260f841f38191162d2ace202826913d60ce41418ab2948313441f74a4f949e290258cca4f0d2a2c6459286ac94b3293c52c8a3d0d2d2b1e5638b2297632ec45914bd9919e237a5ebc8d111b92f5646788dc97a722e44624bd19172230a5e7c89114752f3643a8886979721dc4424bc990ea22125e3c85510cd2f1641988469787))) (q (ReplayFast.packedGroup 6 0x2eac5324a9385f62a4a6b8c52f073635c26a2c2870a0a31441698c5917da351424582f907262bd26ddc1cd14de2fe24dbc27d1719360657a8d81136d36e656a8a629b6f05245794ae18a1e0ed42338ae09aff115c14e8d7e9af321046bc4db597b61df26d9cc7d187d36c62c88a0c97b72d0c3b04c0b9816232a66ec32b19b9363e408852f10462d146c74d2f906e20e46978bda9b5f093c64949b193620aea64cc1490a5d334e6bc8cd3193136b64158da49b57332c569877c9b531e545334da78e6635d2596cb2d13f1369641f8d789b4703a407689e09b4312b42cf84b09b3f14a467480771b29367656a87549b372b545d74d99903620aa6cbc83f1af221726cac5290226025c5b74b259aba27dc58c4b2d8ebe14b433e8691165a31e45d88b2516861d2a665c75519952d56294811316a9332e3af8cc90ed2332a6c9c79114c92cb633e869118f22cb26c8c16b0aa605a2624c0611891337617d8cdc942b348c4f1825114292d9e17382f716cd35860138b7696472c8c5a28d60994f144427e8ca69b1f28f46b04d8d871611fa6b8caef1ae12e965528ba4951f039406e8a8f0a59362e4f189e9160d36261c98ace9a3f0cec68f49c18a5212541778d45138228b24d8c9b10579361e62184570379347e1428d1e97c30e1c5f04c63941e318a6c2c0651835280e2368a0298a731446294d83870e2b9a6aec7731aba1dd26c0c59305ad35fe67f846708a535f62828a3695930be45644d7b93e6279a554c32f09fe2d6a633cb231ac129ce2978a730b1a2e1a5edc3e113cd31de1cd8c7698df0d641ab8c0f07be279a63bc46b156f0a1c2828d1c969b2d3455b4d5b9ab631dc6374d619ac22f6a680cd5b18ee34046334bab98ee356c5d54bc79ac22f1a55fcd61157d282663b8a08964731dc6ad8b22965b31dc6ad8b2c962731dc6ad8b1294bb31dc52e4bb198ee356c5d84a4998ee356c5244a5198ee2942527cc77149d2b566ad8ad49473356c63b8a389773356c5dc4bb79ab62edc3a4875c9ac7358c5544ab79ac62ada6bccd6110a135de6ad87469aeb356c3a24d739ac2214a568cad105a535c6297846b04a22e426b7c39b091535b60de855f038535ae0ef806103752ff61ab8bfc9ad300a469b4b3d8a2a0a9c1b54a339ab6358463b8a3317b6359459e4c639ac62b1c6314d6795a61d7a665c77f0e962eba4bcc1030a792fd61268bf4958b2b145324985930a25e44f2496792d6259c6654d659042334c4114d639222141c4894d619096358442583f910993586298819b10992cee3b78b3a9abf14cc2888b309abb041c08289e49ab7039c39e4c858a5a1d843b68c849ab301740e881bc9aaf32dc4654d55964a27e26a9c24b005e14a2652c493194935460ef8053037d353e0d081ba94b331dc52c4b638eaa1da45b14d4d87660edc4f14a5998f229626a5c46f050e2a6a6a4c4af0b6612b26a3ca1306d22ad25b3c30f16cd351624385af0911285e50b807b08e92bf641b8afd1071350e532877d0f212de61af8b789a8335045ac4969972e25a45be4a659a0229924fccd0113f1299e6808a66977f34045df4a319a0228c2519cd0114652c8e6808b22967b340459e4d418b46287269fc4eb18a934f626584b09a772d3c0f981f09a73114403381bc9603065c0e48b009a6f017c01a8b769a6b323c5174d338a6613d41fa8b5a984b1e0459d8b43184934c639483250e5534be41b83e710712d8e569877c938f26cc4e38b629a5b27dc4f34acd8a6210b45664ab18a5e29ac5584d2b85f62d9a694c533080e2d6254ac52b0246029c54a4c8b8a66143c6454d018f3e34043ce4bb5976a1c5c38f4d039a06132c2974d27832e301a692c28719852f9e5098ab501ba2f9a648c52906de3242691c2a90556278a5aec52f0072077c5ae4d2181a2033429e4d1f84d62d2a68ec41f0b6a108268dc4b10b3a12a268cc05d023215c40884d1783be30845604c73829231ca68ac37b05360b4a689c511140e0dec14d836a9a23100c5464aab886a2aaa687c46f18712ea6233846f037d2b361c58acc9317262c5d44d0d84a6094456b4c738392070a655c4ef17da31d465582ef18e5342e0f581ed19d134262358aa699170fec6454c4b80c2312a5d4ca251751341e12282c094971dcc082877497a714c45bd855916f92eee1e083c31549322e2778c8a980b12f46024bbd977a2eec3b987750eda1d842b9875e94ab0f0c2554c8b8a6628642d28a1c936b26d44d782d4947728ec6454a6594ca29525dacbb50e6d322e6458bd29817322c4604a5394a6302c525881e9a0b294c40e4a0b911e282a674c06319d1340e105852a9a0304841bb852897d30cd4185836f17d12a3e29980e71929311e0ac8195188d32be57b8cae98db31b42994c81990214ca60acc150a592f8e0ab8be29713056c5c4499193222a3a4e4c0591391298651f8a60997f0cb465f4b99973214b267fc3c30782278a67ec4fd143933ee0f581ed13c133e603281bc99ef13bc2994cf58a660fd427e8c80971307ac5c44cf3911a282a678c03716ed2e3e0ff8b8e99db33b42994cef89de2872676c3f509ea33ae1978c5699d301944f04ce78492092c0b34ce583ba070a671c3f50a65338602e806899bf14a41228c9099bb0bb45b34b9587e60e645ca4cdb951e278a65fc26d197d2f460ef81c4951f) (q (ReplayFast.packedGroup 6 0x270a730c2f9092a121272fc52b010a39761048a2e9c3f29bc70f4c3b86f630ea5c7c217171d31ae06983210a5132d66478a1119693006297846b180137962978a6b041237946354e5b94d604ec5224e5992c2257c294807917ca36524dbc271136d395e6ca80cf0a5139260c18e489cab320c5a44e5385c211841694e278726389a728c30f19b9393e09a8d909c9b140c1be84c9140538f671e85329c1b383443d4ad5985a2b5254bc52f02922a5a638c4c105e631c24cecc4719d1387629580cf1c3926de16d842f136d265e4cd8997133a14146c44cc78056331a68ac46f050e3452725cbef026e11f2724c13502d1391e2358a289c8b07bc4634b6b8a52044c5b54e4387ea325c2984b8d97fa29e45c689e6954309fc217842a99e301640138cf0966714ac599855515413906185851509552e061438505170135266a483c1096135265128d489af730bc6bd8c349c7f143c204840b1532289452a4ab7837e11bc55b4d19813e34624e3cb5713e22ffa4e8c52905e612f44e88a25138d38f62788a18981f131c2678c0e9c7705446f44e3989fe2cc25c2c52f07b22e124e8c2f3097a2742661c52d154a14046614c6b98d62792715ce2b13cd37b650981231bda0b326f5c39b08c60ffc06e8c370a592a0e0a48a8297bb13f471b85a316b132366468bdd10fd2f861dc8be0937314cc5518af898472b4c611852c937b26f44dc8dea9b6b14bc0c383ec97b72f6c56a4d7f87e235fa689c33d1a2529265248db499e325446784c25949230926e8c99d1ba131761ff8c5c9ae3261c6b84a2b829628aa653c3f5194d28662998b310b722862561cac30a652e9e0a38ba697d7057c5f54d1f87ee347a5ffcbff10f138de67e853292bb25744ac8c349c6b25844af8c34934326844f14e33898a38326f3c2671bcd2dae5b585289403045c5004e1f9c3e14c2562cac50a6530de2828c369c6327d45ab4d3f89da34fa56bcd0315ad2a5e535852f152e15545af4bf18a6204dc56e4e2795ea389a4fdc53f086611844fd4c6391ae240c6314b4f969e2fc25b9cd2116e538be29880491c1e2e5a5ffc87b19aa2ffa716c1dd038538ae1778c749c5330d45294e278836107416a4e2595ea279c13e82d49c470ccc2788b309307260c5e94e21849a279a70fc12f172d2d76297815d16b938760198a8896bb081c5ae4d6b82ba35aa64dc531042606d464d4e1b991e2a9a70cc12f171135c629784cb1ae137ce29580a7040e048c56d8b33006637ca4b2cb3312ca28ba6f0cde116e315b45b84e1785e613c44e84c7b8a66144c1ff8c7a9c2b13c45ad4e1385e613c423d4ba7827a2e9a708c50f09960eec68d4e0f95ee083c5984aeb884a2bac2114e0d886e10fc29f4e0b870a3282704c05d1b7d381e5a08858984b36d46c94b8188ce2a32678cc8719e1327e2958097193d32ce2988cb3170132163a98c850ede3092702c52f08c60eec1cd8b909c0703542954e0188de119c0e04db594b228fc38f8da70eaa28e46da8ad49bff0924260831a9bfb04d45e94bdb96262f6a5d8c7611761379e13c8b4a986b1ca4395852b186a379a64ac533067a3252562c33d16b1359e299850f07fe2be2570c45907fe2b825d5c52f073611ac5c84a2783f6289a6d5c4ff04f60d4a56aca59147e1c7c6d38bad15aa36ac3a58b131756359c5624c6183f231826fdc46f03be2fca6fcc2ad16c537de4bc81891ab937865098de096c70dec5b14def81ca37bc5784a01842e28026facabf17912a7662c8a9c9be701fc4f24c9f9a422cca6aec7730eea2c746ae8103031a327a6f8cc2f1a62279a57fc2ef092a2bfa526c27314992bae1ce8aea9bdf039428885329b1329e46c489e69bdb0a1c29649c7938e11ea6f5c2d50b2e0b3a6f4c0a703e1379e06a89e49bcb00cc56b4de3897a11d2578c53307ea2bc2677ccef0a6532fe1588cbe9bc328445174ddf85de125423c4ddd991e324a6edcc6913c5376664780390599375e1ce839b148928ae0fc8a2a94530dec5144dd59426270a533c77d14cd2c361ac8b0c9ba7122c2cd8486995b14b42828cac9ba326541788a4c93430dec4d04abb957614b26e7c2871735357e299833d09fe357a6e6c8431ae5372e6aa8b4314a52ce659c88109b93017460c4b698a52044c03d8b6898df0f746374dc783a235b26d6c52f10462d146d64b039a9a2c0a52bca6f14ad29a65098ab49ac7358c5344dc5884a16ac2114b3d86e22cf25edcac517b62eaa505c87d14152f460298bd09b8734144174a15870e3282526c32917fa0d126b7c4fd1add297e52f8a4c999333246c949a1850e11ac4d08a14971b09cc13f8b8c9b83293c5d64985908635da5eec86917b92f1e0cb8a57839235b26d5c74b0ea6298c6d54a538e962c4c6aa8d671761347e1508d1e92f31dcc3ba8b1d12f131762808c5c94f729ec5114ba5931e261c5d24b6786622d9a5dfcbbf14a528c65188a529ac7358c52b4a5f9ac6297a6b9cd73178d332e6b988629aef35cc4304bb5976a35da533c79714cd35d639a8d7495532aa42994be187e62f824c5c9871315311e0f28c469b6b36d4665496d92da2612656c2fb195936fe0cb81cd17f132b62968287195935a60a98d6893f30bec6be4bb1976227e25cacb95140d35a604c8d6896c70ca41b54db59b6a2d8a6dec86910d929960cb8a349757) (ReplayFast.packedGroup 6 0x2f845778a0713423a140748b9108de29ea6f7ce3d1bde369c66780f30a59369e6f781551c7a14c40cb8c5e999f39446678cfe9bdf38f429880f31bdd39fe73f8da6956f07447288e3d06f63a1455b8b6b0732348a6f7c05d1bde38f4742852d06520a1c1bd8abb1b42065c0e68dbf1c022f445144da19c9a14bc265846b1b4212e45854bd197a238f26c9c1fd1b2538266f78529097a38247208529089e14545f48e3c9c13382429484bd06160dbc17989b301ba13dc179836f0a5a0ca42828a4d1cc63632704ce3d0a6238242948def0a5e0c2c6488e3d09962c244d183b91ba214bc71e805d160137462988dd101be14b26e8c4f70a5212f41b782f3061626cc66d8a4d04da37446c64e6796ae0c747334b85970a30226f7c0dd1bde14b42988e2306f60a1c0ae8a8906522e6463d8467055a37646fc8c5d0a5227247324e238a622a24296852f1c463a142358e051452391c1578a829c0b14b4298852f1512388c0cb8e851c0a35926fcc36f061637e402e8d2695132a246f785309733382471e4a898a2a38f40a8805d1a4d29364cd8a4c96eb2dd45448a1114262e6265fccbf19a1264e4c98e3094530ab45144e659cca27bc6d14e73849e0b747394a838392065c5328e011505393e0e48e4e95fb26cc65e4e3b83e638ea5bcc2f916f134b66178d311a5934be410852f1b8628326d6c81b105636b2633cb3918cd39e63ba8e790ee5264e4c989951a5d25664ac895b15f928364c28b391aed38f629983331c79388e29984ff1c4534b66968c34973f2e7c1658a0c972b2b7c2104e7d898a12cc73e4cd199a22e525e8c19717a13a167428d7f1d1603742968b8b1a3e39bc63b852e9aff3a2c079852d1a3e35fa745c0f30a622e2e2968e85021e2e2c1948e8b167a39944d28cc0971729940a78153144134ce29984fd1a652e7e2968505173d38f62888e3c9913323c0698ada9cdf14c473784f704ea0524644838707e62e2c6218a791356345408781be991314142988e6f1ca20dc44f18c89021e361c0d089971bf638824e2c39b0996122c4e28a369bf705246fd4d87829209d41b88d59021e26a45fc8a231b0e2b6423782bd19520b144cf8d1d07260e645b389e69aff3a147458d7e99830e646604d7f8a2a35fa745c331061e2cf2742c3691d0926e618789b894af21644c2495592ae255463e8a569d1336946654e8787261082742ce850a66144471e4e679cce2d5a62ec4f118b93a161bd80f30a593a0e6e18dc09aef20646bb4e67863e38324d4c9ab13512d4e5a98532969f05745a74bc187d612d4262849913f935de5ed8d769bff0bcc6ff49a993520b026e0cb4513092b4e3a58db89b2704dc0b64e05899638125b6c0cf00662db26d1cda30a652eb62358c38989f029c6274de1872e100c573c46b186d310e62181c915cd2cae40d8b2a97372e6c6f08b9c9acb05446e34ba18a52026c0fc8ba09a5f34bc5a2852e9aef26146bb8d6510552d96522857b16c937a60ae82071bd135d66c28ab496a714445a94a5994b235d438b8bac96e32dc42954d8d93ce2fb46c64c45988a27826dccdb91a86364c5698dc0941314ac01c812712e139de06e875e94bb1a4463c8a5c9b37366c5908bae971714c427b8b8a98df31bc5fe4dc18ebe366a5bcc495063a2de2527ca4f1aea1c5c6e04cd394c23674669870097732ee473b4e399c7214ca73fce7f141135de4228d76999721146654d73908a35ca682cd0517812f6e68288309b271dfc6c94bb5976a1d5a531cbb50eb12ede5da8bb69ab7356c5314baf9ab62eba530cd5b0ea9296652c8a60947f296451f4a4f949e2982732c3291cc92bee57d85329cf711bc73d4a4994922f6a575cdc515d528f60728a3c97a305245e84cfd99fa14ca711ce230a6534560ef8d149c870ffc7214ded824e37b2678c14d19e134ae19f8d2a992b32542994d419a8214ca726c50d1c9935c64c48d70942b0fcc50a4cc19982399a740c2e319c139de5de8e771461372e1de8dca9a6f009c05281531a6d39fe5278a3e966b144459a4dcb84a2262a4dbc359136d32562888c9496d7287c0df4a1b8996286a50bca1716d52c4e5898dca97630ee46504de18a56284c5088de09b97372c5d84b6796ce278a5a4c4b7169126be4d78b9099a730b42954dad9b5a334c6d24a3d81ce037462b852c9afb284404280831afa14b251ac4070a65254e4a9894d14de28d26bccda51af2359451e4bd183a22f424aecd5512ba34c45924e7d891e27f273dc28708412b76298804515b92f0e237846903852bee2808aa516b133166628afa9cab0db472a8bc29cf30d8c080852c95e705745794a2f8a5212f45164dfb9bf62b640df4b7196e228ba55cc8230a5e2d145e2497f812e31226e7c5011b9d35460e881491aa12d762978b5d02ba077c01c897f157139de6428da89c170ecc7054e7598862fe25e1c36d06e614fa71cc0e71c7138c67188bfe9c1b383443c4bc197822f0c6b2882e975b29645d64e73850e11ac16c4e71810e3972737c37104ea13dc6e84a7b9ad229ea6e9c39d1ba539b638f8da69af734c46bd4e6b98aa324a56ac7170a5614a43818ad49cd334fc6494c53892612546294bdd97ba14ca72ece5d0a552e1e2888532935f26bc5c34cb18a2232c2733c467186d39966678a0716792ba615b82b515d1398e296837b050e)))) (q (q (ReplayFast.packedGroup 6 0x22ec5728cb716ea2ada53ecabd1b0133e60a98cf896772d0459d4b2b8a62039467680dd0a5936ce06e852c9b0322ec5728d8097b3302c5ec8ae51b65358e5728bdb130a2afc6068cf314762f545a38d63169a2c9c6058abd10da365c5958d991022208c25d8d3c93bf22ec5728d57196e2ada6d6c8211b5936de22b81d31b6d2ade5a38b27156d360665b8b751b672d1c5938db2943b14cc28584fb143935e643d8abc96733a2459c8d78935326a46c04d2d90b2365a714cabd17be21e466a8d8f148638a25a8cd7b16a2060c5754a499492365a507c8d7141d35de51f8a4f14c629846d48d77181a36f443c887b19aa365c2208d2d14a62caa5b6c52b138e2ffc4ca8e1d16da284c17182d296db33547188a6b16d934062198cd894932924589881b1a0127764ee89df14f92e3e0ea811f171d283e46d8a0e958f23645634b2791b22c9a5edc81b17b52d1e4708b469b9b37345e64d739ae62f3255fcabf17992f266e68bc8979737345e54b3b9ae62f2a530ca61167536766ce8b3a9af335e46654da59b4a217a591cb2318cd25964b2852e9b930b1c6e44c5798ae14ca61dc505187531262888c489b37366c2954b6596ca14ba4aac95112a931f607a80f718fa2f1a6c1c53109ee360a53cc53114f213dc5668ae91719356e29984eb09f228724b2c52b0412061401989651ab6321a4e8c0dd0a5929f653e845508a5337e299850119be2a8c70a4ceb8a520bcc29984f106ea0cbc586853309e233ac201840513a13106295809708d631044ae8dae99f733ec6304c1d8292072460e894f013e0194014894d158205bc6c94b1f80c6254a569c0eb14dd2c863a5852b0cfa28fc38b8b210ea61a4452e8ad29c2b14cc1978e149ccf399c2944b6399b210d46f84bcf8a5608245e78b63163d2ff607e80fb172d2e6e04b8b9b1ce3048c7384b9b8a562e6c04b835b06aa2ff46378adb071e034c210843313ae320c29f8c0f13f9337e294837519bd281e25e8a06971304bc5c44d9f80662ac24e2c531188e03844e24c45880e0ffc5364add8a622b74070852b02463112527ca4f0a5531860a58c609caf14a404b8e57019e01dc6cf89e100622532664c75f14b1334e2958a3f0e2e2c84669878901ba332266fc30d19bd2b262828ac89a6734cc2994a5185f2141424a84cb18992cb6294852b185a1c5c381878901ba2cb25fdc27b17f532367058c8c94b31c5c2958c791b352b4e5698c2d14b12e4e1c48b92950b14cc2878b5892bb0a7c5f34dd590f62ffc4e384191baa3872561c53309fa13bc1fa8ac2971306545c4499d81c226725dec3b71315379e6f389e29913340c6444e0b8806382a60ecc47183930f6054809718e1381e55e8e0717bd2fee13782db17f530ee194835705f230ea513c1cb0236289a6d8c52d065e13fc6d88c3c94370ec450d4c8d8a5228946384d3d876234f2638cc710a512f7e5ef8c8c9b7b36f45de4ac9892a2b226f3caa51546379a5d7c74b0e021d7c5d7852d0a5225745294d2b85d634aa52dc4bf14b5366e33e869114ba366a4fcc123145d331607380dd01ca3312695c3091a55271656e89e0988b311c6224bd788d6100c5eb4add8a6204dc56e4d6f991e34226e7cdcf0a5937862358de11ade09ec14c825105b60b526b7c4ff0762132c235839b1ade271414389f9150a0f54128824f1546279c4eb842a9b5f0b746d74de19bc227e46154ba799d206e45d34d5b8a5e04f40a38a449cb714bc72d89e4987f025c0a4803700ca30fa52cc74b0e0229643a985291ab629446a14ba5880a2e926a1cd4318fe1d2c6dc8d43184634b24acc959132526e618889b896db00ac5b649a1976a2eda519c18514652b760e48adc952701840ef8ac09b930b245468b04946700ac6c94a5d8cfa29726d6cdad10b928be056806515692a3e2878a8e98af2a9462b4e6796ae399c1778a2e98cf20842978c6714652b76298819915b934ce2888af898c7236445e88c918c537be06e8def01ca14cc296805d09e2390c5544ad185022b42631ccb718c537be07285330a5a0cbc6f78d331b92284c2968a930a5e39b46b88aa2970b14bc2358b8495cf321c6244a07944a2c3a699c0dd01ca017429980e71a6614c45ee852d140e14a4296899101ca017429980e71a6614c45ee8ae6940f14bc64b84f115512b9e1cd8de115ce30ac64b8d70965f35345974de397de04dc17984f11bc52f7629983ff0a1e2f72675cceb0a652ade5a68d629cff1ca43958cd7186a035c73f4b6394263762590cb2114b12c9e4708b2697030ff45c04cbf814e02a42554aef86f22aaa704c37906fe14fa6f6c2511bd934be67f8c049cff06bc0d8853c9cdb0e6c5734b21964239b2527ca4f164239fa615c46b18562aba6d9cb4d14bd2dd645e8b7497af0e5461c4cb7996e2f5a5baccb711992ef64398882979b21c45e64bb7976e2ef25a3c903168d2b1e4818ac6969b240c5a64b4b940a2d2a56dcadb16e926e62cf89b8929b25346d94dff86ea37fa738ce710a5528e65308a3896f30bbc5bc4d5b94c2356a678c94d19e13a0e7418d2e94c329645304e3b83c6081471d4a5b8996296a739c37b053639ca5cfc52d0a0a2e7a6f7ce3d1bde382457782a70a2a0dc465f8b6295df03cc2964e099c7a03cc7048def0a5a01745778149156d2bbe2968d1f1ca238f429784cb0736) (q (ReplayFast.packedGroup 6 0x39343c48da91d06265469889c714a6263e6068d991b2e31f24f5ca0d0a6207245a980e51c9a21a471e8b750a6634ac6b888590cfa28fc3a58bb50d2231e45278c850f1236a44d08a31050e14144f58987131e0a5c1a08ba5080a2bec6158c571bce359c5a5850b0a12208c55c8af709d622242958b211d062afc70f8bf1032a321c7388c2f1a6233642308aac9ce31c0433e8a3f16ea1d2c5da869118f2293c6428e4d0f1236a45908e830e2e14cc284850b168a38f42828a531b32365c696886d19e628ec5ec8abd17be2ffc4e389f1006639e417c8e671646127c3af8e7119752fc629884bd03862fc45cb8cb308de2fbc09a8a8b1396328a70fcaf70a62072461f80e11c3e306a6b8c5331c7a0a1c2978d7108d62aba506c0e5154314cc27783f5147931f64368c7c9ae729ac6eb4e618a0a21ec73089c6994706dc6ef8ca2971f38f462389e71c4a2aac4d38ba2965f382c5974b5381ca39340728b5301ce359a5a9c8890cfa28fc5ba874b176a1a4463c8a4f190a1e246d489a114621c0c56a8d050a522d4c0e480e515ca2e3c2958717165a30b406e809717b61d7c6b98b750a522d4c072852b01ba1d7c33e8a3f0e962ed43488c79149e32143c48da90e062b545968bdb185a1c5c58f8889134228c468281c90a6638f4143850514a20e6c2358c41162e271c5408aa110b228344348a9b1796303456f8cf317a628ec5ec812f157a395c4368b25149135ce2978823168a30fc6cc88691d1235cc6968cf314762f645ea8b4714be2d345938d57117607f45198b6917fe2af44368d971b4a21645918cf515a62c746728a471a4139362998e3d050e0dec14d8e4d192a357c288833d1ca6101420184eb137239546894aa187ea2a846084dc197b622240e48af110b2370457888591c7a294458b89c710d2358a6e0c52f10462d146e08d9910d234b46b98d6319e62ffc51d8a3313bd374e6f28dd3152d2d4e33e8a3f16ea1d2c5da869118f2293c6428e3d134214c442b8b4101ca14cc5a98c8b19ea1e24444833f1b5228c456a8d0510d231dc5f08df510462d147418c0d19e628ec5ec8abd10da365c5968d9898fb33cc55e8a3b17b134b66068dbd168234b271ec0dd0a592f862978d7117c230aa5bacb7501ca2f725bacb751c7a2dd40878c7d0392065c5328cf9029e288263ecb75021e0dc4298827518fa0ca407989b7187605240ef8db71a9e2e7c68f82a5195226c453c4d1f8a6236dc5ba8d1f04ea394261dc53118fa31dc29749b7865209d40878371053626dc61d837b195a265c53a83f91ae2288c73a8a1f133e32a2728ce511b06278a4cbc37b053614144cb89a91b1131f6079852c967320842978d9916712dd65ba80e517b933266648d5496eb2dd463e89af165614140e48e150336255467c8c1a98fb26bc63e8b2a935f2cac4d7814916ea039428281c9132211bc0e1819b1c2926460728b75132203945ba8533156626bc0a48b2b0392141458a8e15033634e438b8a5d0a562fe45238c7319ca142428582871a2221a45a28b43026e33b442c867d147e1a4463c8a4f14c62edc4448789185a28cc6ce8cd31b522efc6828de110463a0c55f8cdb0a56025c5138149026e072460e8ba7041236c4042810b1cba34d45998c9f02de0b5406989ff1b222bd45e08c5499b7231c66d8989188e38c46068cf314762f6455e886d1b2e36646188b2d10222f4c6a68a5b153e36c44f38bed15be0e4c4e98b9299b7231c5ba80e50a66141470a8b15135e21a45a28ced10b22acc4448cdb13c62cb466e82fb1b32127c2418d97082e36f4436887b19e62af451d8bd8932314a44c88cde988f0b741268c929bc307245fc8c73029237842958097188e06f40e18ce902ea042c72f4de19bc235f24d7cb7501ca2c2e297846b0736132c6b88533065e141458a8e150a1614245518cdd05f6128c6268b0b135e123c2488bed1b56382421a8bfa96872dd40728ced10b214cc33e8a3f0d2231e45278a63176e141459581c911122d0c3c488bb15ca2c5470a8ceb0a1614240cd840317562d140a48c7310d234e42378e130a561c5c3818b2d185a309451c8a6114ce2efc5ed8d05130a2afc63289b516ae2cac5ba888901ca33b442c85050a662c542858509039238540cd840317562d1443481491a7231cc2378e13165a33ac2958c2d0e061a4433e878918f21c5c6128b43147e293c5318a611472299c5ed898511762edc5df8d05157e31944da8097065e0a1c1048bcf16da30346798d81157a21b46cb8d99104605d45cd4b57918e2f545a38a5f169a2c9c6ab8cf3181a21ec5ab8e61882e39824dac28705ba36bc62c89b51926208c1bc89ad1b3239f46cb8e0d10da36f45058a7c9757142428584f115660cbc2978d71099611ac52889e319ba0bb417d849b094611ec6008bab1616123c4ea8dab15de2fea709c2f3097a0dd414385051566384c70b8b0d1a22125457a8cdb144a324c4d38c68961b0cbc2788b0d197935f614f846f02920a1c0e4817502e205cc2958d91025e33a44f68d7d155e37b45b84a9f84de0b6c54f8d070792100c6504a5b9566296c0918c3d1c1632345128dff01a62ccc5088a9113c62c0c6448bbc94b714bc6b884cb07360ec452d8a73061228941e38aa31761339e0e48ce696eb03742964ce78292339a683c37515662c1468389e2996f) (ReplayFast.packedGroup 6 0x21a438b8e771b3234b46798bb915722afc51d84ff13ea2f646c088c7138a267404089e9006e02945608aa31cba11bc5098d11160a2a72550c0e5154135c60728d7099ff039471e85310a6613fc07383f5190135266a48cff197e340c5044e7798f2292c3a58d551cee366a739c28708d639cc5ca4cb1996203940738d66996332c40728532996332c41fa84ef147932c62988cb1141a2a4c573c52f0a562cd44aac955163e2b9a658ca0d196214c429489550a5635a460d4cb18a5238f41fa84ef196225fc2954a0d9c7a283407285331bca359c1a08b809bcb38f450680e50a6634ac28282871bca11bc6888b05097a272c2028aa3144a2b5426a84ed09d630142578b49134e13247354ad581ca2b542988a0d0a6614ac5a988c71c7a34ac6b881c91396066c0de899d0a0a0a1c6f2846f1a222c145518c47163e372c10484bd17e614c425e8e3d0a0a27cc5f68c751c960bbc5e989e7036e3a1a5f9ca6b17e60e4c65289cf15352fce4638e2b13322fcc7128a13191e291472d8e4512c9272e50680e50a6639346f2846f15aa38f428282871a2234ac582852b1ae214c45a988c71396267456e89c513d202945348cc293972d4c4638e3d1bca11bc50680e515aa14cc61c8481073a0a1c28289cb151634ac6888b051b9635c429582090a6212f467e84ed09d62d9450680e51c9a2b546f2846f16a6231c71e85331872120467e8af7050e2a2c2988b1f1a5614146888b050a56072425e89f3008e06dc5f88b83032a06e45f78c87156a377c5098a9c96cb29ac5b28c8f0066376464989e506fe0b7417082db15ea31540d984431bbe0c7c73e8445078e29046da4cfd9c7a0a1c28289cb151614cc6958d11160a12f467e8a1d08f6315c28482ef061a2e3c1bc8a9c9bcb039471e8287141a14cc6958ad51b9614ac6b8853110b22d4c4638de519aa31fc434867d147e2dd43a58bb50d2231e45278c851c9a1e246d489a1146238f414385331a56372c55c8df510462d144448ac1133a22ec632871716423a0c6068cf31b022af44368d971b3235546cd80dd0ebd372e2358dcb155d2b5607280e719e928360728a0d01ce359a506c67d147e2dd43a58bb50d2231e45278c8501ca39343c48da9141a21643818ad517b6208c7418dc3134228c4682852f168a21a46e6888916a6231c2958529187e271445d8c6501ba1d7c6168717165a36646cb8d2d10da33cc6c08abd1c0e271c73c8b2297b7283429881c901ca14cc71e8287073611ac54081c317b638f42988e6d0736352c295828708d62a0452881c90a522fe46208d7d15be12ec50d8bd309aa2fbc0b18165142d2f6e33e8a3f16ea1d2c5da869118f2293c64280e51c9a1e246d48ad51c7a2cb45ed8a51162e26845188d05138e283442c89851796037429881c9050e11ac1cd8a810996222429985051ae236b417d833f1b7a31345ce8cf3092628ec4348a9b10da26fc55e89e71b5e34e450c8473196d283607280e719e92d4e5a980e5141a38f42998d2b0a620a1c28289eb170230ac14f8299160a2a8c546846f158130ae71e8b5301ca14cc50689eb1702222429881c910d214ac615819b038611bc33e8a3f16ea1d2c5da869118f2293c6428e4d0f1236a44d08a310a6638f46958aa31b962ae442c882316423a0c55f8c470e2e100c5128d71168a35dc33e8a3f16ea1d2c5da869118f2293c6428e4d0f1236a44d08a310a6638f46958aa31b962ae44118b211d062afc6238403144a12f406e80970ebe296471c85331c7a34ac5518dcb1046100c5128b450a16142426e8b3f0a0a39841048dd4967f30346798a3b17b22af44368d97186236644088d551a9a1dcc3ba8b3f16322e8c1b389fa9c7330142578b491c72269c2648e689aef1c046bb8b2f0a1614247338c0d19e628ec5ec8abd10da365c6cc80dd175d30ae71e8b5301ca14cc4f58b8116a603947268a0d1c7a39b429589eb10d22dd42998d2b1ae22d1442c878918f2222438b8b21147a13b42758c2b111228f45a980e51c9a2834434867d147e2dd43a58bb50d2231e45278c850f1236a44d08a311c7a39b455c8859104614c42998d2b1ae227ac2958b211d062afc5a2828701ba387c3af8a05008e29645358dc11c7a34ac4f8824705ba279416082bf1c9e0c4c1e28e0b1bb537066e089991846271c6aa898e9b8329ac04b8b7501ba14cc27688690cfa28fc3a589a10f1228c455c88231d062afc4448b451c7a14145f68dc114d627dc4e589e508de00cc56b8dd29b832c646aa8dc10a16135c0e487891c7a14cc69585051632279c6aa8b79138636645098d971a5a35d44368cf313de04bc51d8bd913c628946c88abd076e2e8c7064c2b8e0235dc7058b2f1a9a278c5128c2b1612262c4f98d03191e29ac6868dd71a1d30ae5a288691c7a39b4411871718f22dd47268789164219f451f874b176a1a445278c851b5226845188ab91d062afc3808c2b0a660a1c282850b14a637c466c846113952e06695850f170234ba6bbc67d147e2dd43a58bb50d2231e45278c851c9a1e246d489a114622ae44118e83157e20446188d771b2e33cc4368a3b17b238a46bc4a538e0214cc284867d147e2dd43a58bb50d2231e45278c851c9a1e246d48b211d061c5c5a28a531ce236640548d971a5a399c63e4c2b8cfa28fc5ba874b176a1a4463c8a4f190a))) (q (ReplayFast.packedGroup 6 0x14c429785bb02a20724203897712aa34e467c8e1909421294639846f1c5a291c50084db1b2a35145098207014e34ac5518c471316323c65a8971197635cc2414d958a5239646ca8a2b18363484070897d1936084c64e81b11b3d357606e852c988b101c1fa85310a5e0ffc6228e3d14da072467c8e19118e208c5a289770f1235743a5867d147e2ed4579869118f2293c5dc8bc5190a36a410380a702a22c7c69d88bb00ce21a44ab8c6b01ca2224202840310b2335c7308df50e2e2c846328e83181a33cc6058abd10da365c6108c31165a2c4c4088d2b0e02278c06e811303f2331c5928cc89c33386460d4c4587ea14c429783ff00ba325a4abc0dd0a5931ae63583f50a6214bc1ff840712ae38f462281510392029c1038af303860a1c237806700ca14c40e489f50b72101c07380e10216383c64e8971191e0b5471382dd1cf531ae06e852c92af017464b4cd799ae253c4ab8c1a99af335c6358e3701ca14cc2888c2f03a2017406e8c330a5a2ecc0df846f185a2ad46b08a1300da386a66bc53101ca14cc1fa84ef147930b6052852a9c6f31ac28780e50a6530be6178e3d1c6e052c2958c6b185a112c20383f50a6228040e48cd6985b30bc6358509185a14a44cd8df1072630bc27e8acf08722b8c61b89d0933730bc27e8e3d1c6e052c61685290a56081c4cd827d13b630b42948e37185e09f44cd84fd1c7a052c29582071c6a0fd45a84e359c6a38dc4f98a6b04fa30bc27e8e3d029614ac1038c6b1402072457589f3186a072409a8e351c6e29ac16d8c2f09fa38f40a58c2d0a5214ac10380a718d61ca422089bb087a2f4c2038b7d16ba326460b839d1bae2a5c64780bd037226f455a4aeb95d6112c2038cd693b714c41fa8b5099332b8c64c89db13b130be07285329c6f38dc6358e3d094e12842528c2d0a5212f4297839b0a561ca43958323185e34c427e85090a1611ac60089c10e521cac616852906460c9c555827d153127066f889c11622273471d84eb194938de0728532953311ac072853307362a6a616cc2d0a552a1e287853298d731ac2954cc581ca14cc07380dd198a2d62635c0e50a6631ac6168529150e0c3418480dd153238dc2964a8798d630b42948a87097a12ac22483c114aa2bea662c5010a592b8e3958ae30e5131ae072853301ba14b428080e7150e38f402e8c2d0a5234c4395872918d6331450c8d2916b214c457b8049039a38bc5bf89811af62fdc7218e7b071e14ba583c3ff0a652bee07280dd15f614b2571c46108da2b8a543ca87185a14a40728533080e0ffc1fa8405080614c40a88a0114da07240328cd70a5e2c1c69580dd0a59335e298872b0e52035c66b8ce5148e14f464d8c351cfe37f271bc5330a0225d2543c0e5150d35ce4f98d72950f2a1c297815d040e14cc0538c2d0a5238d471b8af909fa33bc6ad8af709da14c40e4897313e630d4535827d15d63404521846d0992280c60b8d47073a06e45af49738a6613f471b84ed1ab630b42948df1072625cc6168529159e11b46804973986e27424bac0e716b12a1e73689d096fb13f41cd846b182d290e298813514862df25bbc05d02a6009c0528b769d0304547404c9988d632645d44aff897a2bfa613c2511a11367e6cf89e493832fb424589c1184d2b162998501158937be2958cf11bde0384073852b022a01240728501150e25d44b98e3f1666042c6b38dba950f03840738af7150e01746dd4e3f81c2025c08685291b7634ac25e8e3f151d25ce4b9896f01fd35766f78b2892ef043c536497592ea25da6fbcdf7031635724bbc97701fd2ca659480e5161603742964b2981ca14cc27e84f116522f74653852b16aa36cc0e48e3d02962c7c053853309e212846f48a2b01ba30fc67d852d155233b42038c731a7211bc6a28a131aea25ec5fe4de99c7a12742538db3039237a4299852905e613c423a8bef06ea38f40a58c7113662bf45168b61161a27cc6a9852d1c9205a46f98e0314d52ca60738b3093b327645944b559c7a312c2954de9994e14cc27e8e3d029607cc5ee852b1bd207a40f38b5519d236cc1ba8de319ce31144a98a711a822d3c4fc849d094e14b45b083431551329e6538533066638f4699810f1889329e2998ca70a613a266cc8b451d1130866cc8b451b2d37be6f7852a97f307345fc81991b76308468b8c5b037e323c2378aa69cf72b7c73d4d019a022d8a6f5cdeb0a6536ce2988ced1b652d3e71e8c3f169d2d5671e81f316aa306a605cc0b11762b946314e3d986638f465880e50a6613fc550850f1ace0ffc5dd8341067e31b46ad84ed0a56396425e8e111a3614bc26284c91a920a741438d3f08ce277470482d2954314ac5508cff01ca14cc6588e5915262b9a550caa110b203942998e3d16ea3934658852b1cb234ac1438d711b96208c4348b450f1231e4444895b0e2e2c8473b8d991b2e21b451d8bdf157a363c7188e0b160a278c71e8b7501ca14cc7268cb10a56396469582871ae2372c3c487171cee22245508859168a208c63c8b211b32365c51d8bdf1b1e382c33e874b0d22292c71a8987174a101462b8a051c3e1c0459180dd0ebd278e4f18a251a9a2fd251dc88919fe38f45ba80e50a663934658852b1cb234ac6b88b45050e372c4118aa110b219f451f874b176a31e43488a4f190a1e246d48b211d06) (q (ReplayFast.packedGroup 6 0x34dc2978d51146a2a3a69bc52b157e34dc60d8abf029e297c6f58dc6946b28d46238530946b28d46238bea946b2afc02e8a35160e29b255fcabf01ba14b2623c0e5188d35160728d449bd703946f54a3581ca28d25adc0e516b52c1e0728b0699ef039467b4abf81ca2afc5618a9d00ca018c3c48b290e9628fc63c867d1c7a39b42978c811ad61a445278c851b522ee4411815111122b942958b21014e081c6e18d3b11762cb40728e3d157e0544561852b014e2a7403280631cda14bc1038d3b1176208c3c48b290e9628fc63c867d190235ac3488a4f190a36a45908dc30e2e019c5dc8b4511120a1c57280e701ba306c0858cf50ebe14c442c8d9b039228046398a47171204bc7418ce510d22f2423788c717a631945ea8d991c7a14ac1038717165219f45d78d5503f238743b98b1d12f237dc4b68b729b3336646108d2d10da33cc6ab8b4d141e30a455e887b087631641bc837f14fe271c57a8ddd12e12cb62948b2d1742396467d8d991d122ffc4638b3b18ca2f544ca8ce319ee28f24cacd9911122b9442c8c2110d234b44368cf3157a355c6148a0f169929fe0728e3d014e14bc25e815100ca018c1038d3b14fe26544cc849505f22bfc6ef8e2b0a622fbc57b8cf903922f4c5cb80f9188a38645458e33091131660728e3d157e14ac0538e6d0a5e12f40a88a9d00ca018c1038d3b00ce32046b5828714fe31646288dd917da279c6558e2b13ea0be46ef853115ee2fbc0e4896915620e7461c84851c5a2a5460a4a9d81ca2afc71e8c8114da14c40738cf4990332040728a9d053238f40e4853115e233d455284a5142932060728a9d157e3204509898b1c7a39b42978151050e29fc5798ba9154e372417d8b36953b03946408a13153a072429880e719e92a760728abf131638f40a88c8117520a1c53f8e6d0a5e2bcc54e82f9166d284e71e8ac31426300c55a4ac381ca2b0c4c58b869587039455f8ac30a6225dc71e4e6d81ca39b46ca828714fe11ac6888c27157e2b1c298839b150238f40a88a6d1a1614ac62781f90a5234ac6c54c27957e2b1c298846b050e0e6c5408c27158e14c4235828707362a040e48a9b17a604bc7368e3d18a62afc5638531039211ac143839b150238f40a88d6c98a7314c509837b145e306a613ce3d00ce29b2629c0e518a6309c5658aa2953703941cd846b050e2a6c2958ac9157e2b1c2988a8114fe38f47398adf189629b40338dae966f039c06e8b36957f03945838a8e9a5b21a46964b3b96762afa696cd2d12b230325e4c869179237345a08a56957f21644348abe97d738f402e852b17d614bc71e8cf10a6203947218e3d01ba14b44ba8a8701c236ea5f5c52b01ca2fac29484bd1c7a14c459a80dd0a5a2c6c5878a8701c201746198bb312aa2ddc0528c8f17ce342258dcbeb0a52039459a852b01ba38f429880a906122c6c02e8b591892039c55a8a1308d614b46a28c3318be2f5c51a8b051a492d665f5852901ca0c341848aa317d614a407280dd0a5a0c346a28b5917ae2a9258dcbeb0a520c3418480e501ba14b45438bd716352fae0728beb1c9e38f42988a871866317a5f5cbeb183638f42988ae100ba393c0a78c0695c32b846704beb8a56338425d8e3d17d634f42974e4f81ce14c46708e4f14de03742964a6f9c7a28d46a28b8716b203840cc819514de333468c8ab5142614ac6a28e3d18922fac29782871b9e30545d683b11a1237144df83cb1709393e02e8e3c99c314ac0728ce1146a393c71e853103ae00b40cc8195198a039c51a8d32998b037402e8cc501c230cc2968c49176a32e460c8c8f14262a9a670c0dd1c7a14c402481d7005a3384072852d1c7a2a142978def1c9e039c298804903ae00b407180e11866260c5e18d91182629dc6a28c8f12c6324c4f28d3912d632bc5984d91997204bc6c8896716f52a1607385311c7a039472780e101ba14b46a28a8501ca357471e4a85950a01745f38bf89bdf03942988def00f225844af8e4f1c7a04745b7852f01ca2cd44a8897f0a552dbe5b78be50a55254672780e50a5e037429680791c7a047401689510a56032c5b78e3d0a6201240eb8e8117ae2b4402e8be695a32b444c689ed150e281a4f6ce3d13da29bc6198d5895a32c145688d8a92a314bc2958e4f12a2253c71e8aed17ce35bc5bb4e4f812e14aa6f7c0dd1bde14b24c1c531026a260c7274ac781ca039c67a4a8f81ca2a3a5a6cb4d01ca2b1a4bacd4512e92c6e6a28b1a99c304546704b87970e2b126f7ce3d1bde14ca590cb2916413a267448b38984330846d64bb997722ae26c2cc0317cd297e0ca8531033a039c67a4b4d969a297a640c0e501ce262c6a28c810a6206546c2498b834228d25dac46f088e06fa51fcb290e9619f451f8bb4969b03945a64d5d9aba14ca623c3f50a65311662285329a8b14042994d2b9a5614ca624cc490a652f5e5eb85329b9f373c2994a8f951e14ca5d6cbad0a652cd659a85329c87390c2994ae195c214ca688cd110a6532ae6558532995f32bc2994c15982a14ca61ccc390a652b2e565853295472a8c2994a9b953614ca552caa50a65365620285329c5b13642994cf989da14ca692cd250a59325e07380e5192e13f42994c9781ca11342288b589abb01747214c4587ea14c42978c450b76357402e8c969abb35746228e3d07ea) (ReplayFast.packedGroup 2 0x37455f8beb0a5a351451a80e719ee2d6a55fc52b157e306c2968d3700ba36140b08c970a6207345d48aa7191e2f8a64bc0e7146a14b46a28cf716b5306e55f8d370a5a01746c28a351a8a306c64b846701ce349260dcabf1836297c60f4d37957e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a40080000000004000a000000004000000084020000828000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a40080000000004000a000000004000000084020000828000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40080000000004000a000000004000000084020000828000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [51, 53, 59, 77, 86, 91, 122, 157, 159, 174, 215, 226, 229, 231, 235] 0x8a40080000000004000a000000004000000084020000828000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ false
    have hv : Q7.OrbitH7.ext p d 25 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
