import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1161ed)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1d239434865)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e234467891)) (.fork (leaf 0xf21a432849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5a034)) (.fork (leaf 0x14227c4e891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2022043f87d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xbf57723a)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be35c6789f)) (.fork (leaf 0xee1cc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1be3646b857)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2444788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xce595242)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c634c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c4768e9)) (.fork (leaf 0x1722844c889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235469855)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x105147) (leaf 0x1322240c809)) (.fork (leaf 0x1c62cc51883) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ce38c63867)) (.fork (leaf 0x19226444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10210418821) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc3585b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb6565234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xda19426845)) (.fork (leaf 0x1d22e454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b1)) (.fork (leaf 0xe619c32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e27c4b893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622b44682d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x10c169) (leaf 0x12e82c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744c821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18622c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232462889)) (.fork (leaf 0xee1bc34867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422744681d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021e43a869) (leaf 0x138840))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb255d2b8)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd1d9c336)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1151c5)) (.fork (leaf 0xd219431845) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ea1d439865) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1da3ac568ab)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2444688b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xca58d240)) (leaf 0x1ee2fc5b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a433865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021f43a85d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xba56d236)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23646a859)) (.fork (leaf 0x10616f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1021842c851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc738af)) (.fork (leaf 0x16a2744a815) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c6989b)) (.fork (leaf 0xea1cc29833) (leaf 0x134838))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622b45288d) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1101d1)) (.fork (leaf 0x1d21a432829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x79072)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f841) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc157b2f4)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x129822))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2844e89b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1de3ac738e3)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239c64869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x122894)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21d439855) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21b435865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623445883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc8589310)) (leaf 0x1ee2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f4768dd)) (.fork (leaf 0x14227c4b81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8569236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646a859)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x124898)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18e31461883)) (.fork (leaf 0xd619431843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422644b889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1da2b45282d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x1d61bc35863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x1822844e821) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3a473867)) (.fork (leaf 0x13224444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc4d82302)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d236464889)) (.fork (leaf 0x1ce1dc34867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb4561234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722a452889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f63ac718ab)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x123896)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0xea1a432845) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62744d88b) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21dc39857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3946a8c5)) (leaf 0x1de2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43284d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee15c1b817)) (.fork (leaf 0x1111a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x121812)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21a433865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15422843) (leaf 0x85)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbd5732e4)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1021c437851) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xdb5af24a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1021842e851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1d439833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023e440879)) (.fork (leaf 0x1622b45588d) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1a233c48851)) (.fork (leaf 0x1d21e434865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x6a054)) (.fork (leaf 0x1c22844f89d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f871) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce33c63847)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d9)) (.fork (leaf 0xee1cc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1d239c728e3)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c63857)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1422741081d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e2444788b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcf597242)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619c31843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea35469855)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x109147) (leaf 0x19222424809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc758730c)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1ce19c31827) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f47a8ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b806)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd65a5348)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x202304588a1)) (.fork (leaf 0xce19431823) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1de39c678af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1da2b45288d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635469853)) (.fork (leaf 0x1d61b435863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844e891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x18624c41803) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc3d802fe)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17a2744a81d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ce394718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb355f2bc)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b432863) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ea1d432855) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f63ac5d8ab)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43282d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d452825) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2744688b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x108159) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219c32849) (leaf 0x12c828))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20238460881)) (.fork (leaf 0x13e25c4781f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239452865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x125643484))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbc5712e0)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x10a16f) (leaf 0x133836))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12581a)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x118a2f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf61dc39833) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae354698c3)) (.fork (leaf 0x107169) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e88c)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744d81d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x202384688a1)) (.fork (leaf 0x106a0b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb155b2b4)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ae34c4b857)) (.fork (leaf 0xe21bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd159b244)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1c61cc35863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1d439855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15626c45883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x120890)) (leaf 0x17e2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f88f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x102a03) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb956b236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235464859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd85a9248)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631c61883)) (.fork (leaf 0xe619431843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10f1d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x18620c21803)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1d239c63867)) (.fork (leaf 0x19224444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11f88e)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be344678c7)) (.fork (leaf 0xee1bc33863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb5563234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x20230440841)) (.fork (leaf 0x1722c454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xd4da2246)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1de39c678c7)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1171a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x11218d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xcd593242)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c234467891)) (.fork (leaf 0xe21a432829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x87)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1da39452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11d80a)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1021c436851) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62bc5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdbdb035e)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842e859) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf61dc3a873) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2023c440871)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1e234467851)) (.fork (leaf 0xf21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x6604c)) (.fork (leaf 0x1822844f89d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xbfd782ee)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1be36c6b8d3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb613425843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e2444788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31843) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea354698c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x107147) (leaf 0x15222414809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee39c63867)) (.fork (leaf 0x1922a444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc758723e)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ce19c31847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61cc3583b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d66234)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1942a845)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4346)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8a1)) (.fork (leaf 0xce19431843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2c45682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844e891) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14624c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f2fc)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232462889)) (.fork (leaf 0xde1a433847) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2844e81d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1ac3384f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1622b41882d)) (.fork (leaf 0x1722a453889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd259d338)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1181c5)) (.fork (leaf 0xd219431825) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d432855) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de3ac578ab)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b43284d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xcad8e240)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e478881)) (.fork (leaf 0x1be2844f81f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1d239462865)) (.fork (leaf 0x1021f42e83d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbbd702de)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b23544c859)) (.fork (leaf 0x108a0f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd9dac248)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1021842c821) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e2644b893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f899) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x20220438861) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x112a23)) (.fork (leaf 0x1422744d81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023846c8a1)) (.fork (leaf 0xee19c2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb0d5a2b2)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd0d9a244)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac31823) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023c4688b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1de39c578a7)) (leaf 0x17e2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea35462855)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x120810)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023f4768bd)) (.fork (leaf 0x17e2844f88f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3a472865)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd7da8248)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c631461883)) (.fork (leaf 0xd619431823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1da2b44682d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1d61ec3786b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844e821) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d239c638a7)) (.fork (leaf 0x15224444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11f80e)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1a433827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb4d62234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd45a1246)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b8c7)) (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1161a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c72869)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a432849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3785f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xbdd742e6)) (leaf 0x1ea2f45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d85b)) (.fork (leaf 0x1021c437831) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xde1ac33863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3945686d)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdbdb024a)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1021842e821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61d439853) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2b45582d) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x72064)) (.fork (leaf 0x14227c4e821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc0d7a2f2)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x19231c62889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744d895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728e3)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23a473869)) (.fork (leaf 0x15e27c4888f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x122814)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 4 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4748d1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21d439865) (leaf 0x11462126a))) (.fork (.fork (leaf 0x107151) (leaf 0x1ea3945a8a5)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13623445883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc7d8830e)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12b826))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1f61ec3983b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb7d68236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde19c27847)) (.fork (leaf 0x1762bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x124818)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1de39c6786f)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11620c05803)) (.fork (leaf 0x14227448821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x18628c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc4581300)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12a824))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17a2744681d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11a804)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a452889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1da3ac5586b)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123816)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca19431825) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21dc39867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b42682d) (leaf 0x130830))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13e25c0f817)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d239c728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xcbd9031e)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219c32829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xca13422843) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbcd722e2)) (leaf 0x16a2cc51833)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1151d9)) (.fork (leaf 0x1021c437869) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x20238440861)) (.fork (leaf 0x1d62bc558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12589a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0xd619c32863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1cc31833) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1da2c45688d) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae35469893)) (.fork (leaf 0x10a169) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e899) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c718c7)) (.fork (leaf 0x14622c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc2d7e23c)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1a232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17a2844e88d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43b869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb1d5c2b6)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be35c63897)) (.fork (leaf 0xe21bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15229c52889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd1d9c244)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1111c5)) (.fork (leaf 0xea1a432863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc32855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1622bc568ab)) (leaf 0x1de2c4578ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43584d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc9d8c240)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4781f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3a472865)) (.fork (leaf 0x104a07) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb9d6c236)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646a899)) (.fork (leaf 0x10116f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625449883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd8daa248)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c631c61883)) (.fork (leaf 0xe619431823) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x1722644a889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x12222408809)) (.fork (leaf 0x15629451883) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15226444809) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc658523e)) (leaf 0x1ee2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be33c6388f)) (.fork (leaf 0xde19c31847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3583b) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb5d64234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3382f) (leaf 0x132834))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba15426845)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x10815d) (leaf 0xd55a3246)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea19422825) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b897)) (.fork (leaf 0x1da1b43284d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x11518d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1c234467851)) (.fork (leaf 0x1d21c434865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5602c)) (.fork (leaf 0x14227c4e899) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ca31452865)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x11d88a)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021c434831) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xf61cc35863)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1121ed)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcba154ca85115e0aa445944b586720cdc19744ad861a0c4c1a944a99e263c8a209c4131ad512462098d68891f104c6b3448d88263592245c4131ac50ed61da8c80890b0ed463f447f876a31f223ec3b518f511ee1da8c7887830f046394477878231c223ac3c118dd11b61e08c6c88cb0f0463543c98792315222dc3c918a511661e48c5088af0f24627445587923132229c00b188911461fd8bf0889b0fec5f7444b87f62fb2224c3fb17d5111e1df8bce879f0f3c5df4445879e2ef21e9c3d317610ffe1e98bae87732e841ff83b91725110e1ff8b8e829729dc0a5405594f6015221fc843134910ee1fa810288731d1c5888744867f0cfc19744338d821d12218c74b0d561c92034c069065d10be1bc85ff112617d220acd7d108a35fa209cd5f00023582205c24f0d961ed2204c07700e1101e53f872516161c8a202ca0d135d100e5e38bc907d7182454043c998920dec62543c198ce1b3463443bd98ae2b2c62c43b7990632140c0c1810dda29fa1dacc7506fe31da1d9cc3518662b1460540f181d2307a005c00b185e307c1c4800b07de0fec61780f117c22fc4601800b07f60efc61780f11862305c60c8c0b17fe2fbc2018bde87132fd45618bf681e3307c5eb8ab717b1002e20280f107f62fcc1f78be507d62f541e78bc5076a0ecc1db83bd07820e240058f211e3e2d52005c00b16c50e261c48b7087830f045bd43bd877a2e221dbc3b717310ece1d98ba8876b0f245db40f187f60fbc1df83cf07a6301c6048bf517ee2fc45f08be317ae2f445df8bb101e20ee41da8b9117262e345c081a516fd03c65d080f1173510161fd83ef077e306c60e8c0b0802300c5f88be308072f3c5e38ab3179110066058bf5157e2fda1ffc3ff16fa0dd45bf43ff876a2e021fdcbe706fa2fa21f7c3bf07d62f4a1dfc3ef07f60efc1dc83b517462e945ce8b9117262e345c081a116fd0fee1e98bb287df0f3c5e043eb87d60f4c1e48bb487d70f3c5e143d39756000c5d643cf97720de45dd43c987660efc5d343b3876e0ecc5cb43b7877a0edc5c343bd87820ef45bc43c187820f2478f8f1d16a50f260058b6087830e245b743bf87660ee45ca43b3876e0ecc5c243b7877a0edc5bb43bd877a0efc78e8f1b16a10efe0058b5e877b0e245b643b987660ed45c143b3876e0ecc5ba43b7876e0ee478d8f19169d0ee60058b5c876f0e245b543b587662dcc1da83b71e2e3c545a543b780162d621dac38916cd0ece1d983b51e323c5c5a643b580162d6a1d9cb69071329ec5b2400b94ee2d5a004c0091612002a1c3c009160e002a1c2c009160a002a1c1c0091606002a1c0c00915ee002a003c00915ba002a002c005154a001a1bfc0051546001a1bec0051542001a001c005153e001a000c001153a000a1bdc0011536000a1bcc0011532000a1bac001152e000a1b9ca7d14f22a421a9ca7b14ee2a3a1a5ca7914fa2a32197ca7714f62a2a18ec00b14ea002218cca6f00150c26534800a8607299c005430194c6002a17eca5100150be6526800a85df28ac00542ed9452002a175ca2700150b6e512800a859b253400542b79296002a15ac94700150ace4a2800a8563216400342af90ae001a156c855000d0aae42980068553214400342a7909e001a152c84d000d0a8e425800685432124003429f908e001a14ac81900050a1e40a800a850b204c00542799022002a139c80f001509ae370800684d31b7c00342678dba001a132c6db000d098636c800684bf1b5c003425d8daa001a12dc6d3000d0966368800684af1b3c00342538d3e000a125c625000d091e311800684731884003421d8c3e001a10cc61d000d084e30d80068423185c003420d8be6000a105c5ef000507de2f6800283eb17a400341f18bce001a0f0c5e5000d07762f1800683b7178400341d98bbe001a0ebc5dd000d07262ed80068387176400341c18bae001a0dec5ad000506e62d48002834b169c00141a18b4a000a0cdc0070b4600120ccc0070b4200120cac0070b3e00120bac0070b3a00120b7c0070b3600120b6c0070b3200120b5c0030b2e00020b4c0030b2a00020b3c0030b2600020b2c0030b2200020b1c0030b1e00020b0c0030b1a00020aec0090b12002a0aac0090b0e002a0a8c0090b0a002a0a6c0090b06002a0a4c0090b02002a09ec57d001104ee2bd8008827315e400441378ae2002209ac553001104ce2a78008826313f4004412f89f60022096c4f90011049e20380088247101400441218806002208ec401001103761ff800881ab0adc00240d385660012060c2b1000902a61578004814f0aac00240a5854e0012051c26b000102861348000813f099c000409d84ca000204dc2610011025612f80088123096c004408b84b20022041c16f000902060b5800480fb05a4002406d82ce0012035c13d000101a609d800080cf04e40004065826e0002031c13500010186054800480bf029c002405d8146001202dc09f0009015e04e8004809f01b4002404980d20012023c0610009010e02d8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd8e1b18a8486cf0d9c542436986d22a121b6c36d150910361c0840c86d70dac54246e386fe1b8a038c37900e10b7e16f8a828e4b0dd401542dd85ba2a0a15cc005057114061c18500836306c453f41ab835629fa037c00300dd069e0d38a7e835b06b453f41af835e29fa351c37b0d45098e003826285cf0b9c54142e585ca2a0a170c2e115051c7638e8a7e8e3f1c9453f471b8e3e29fa2bfc38714d900260048a708a371e1c54044598a362a22225c3790be90f4e004857e87130dec3bb86c50d4500f601e8a82816b116405a8c3d076630cc61a8c3f0d0e307c6118c0f07a62fd40648bf6816b1c6c2258c1f07121c6c05a83d318222fe422486bb080611141ff86db08862e2c5548b8c8713302c607838907a502d65fa80b517ed06a60d48a7e8e77248c31d8912859f0b3c169832e817f031405f832e8e4f32dc3a98cb88837106c19744338e9610ca391c8e711de2a5236dc6db173d112e2258c268da31b4477347218da23b9238dc44b1851100e2018bca8d771aec5ed4719950600e402782e08e2b2a04302871395021f143c5471189ba132c549470b9b9a0c546e7470786fa181447986268e0b34243e48d0a8e07387c46f8e2081532a0c16f80a905c11c063b081eb06e61bc600283528ddf35141278d428ddb345c6848adb1a151b864748a9485c70b8c54146df95060b9c55382e28dbb0a041b24647942627822d7c8db11ae2a52229c4db02ee129a226c6ef0de60d2a223c23104411006118822107f708040ff832e87df1b2c39e43c98e021c0c1a543c186ea16ba1dfc6fd0dee0d2a1deca810f1e2c9c3c543b58d521e1a1cec6c30f861eda086c89311220d2a083c107156a04321ccc39d07322a4a078c91516822442005c3bd0dba0ed41e083cf18ca0f24226844700160efc1f783fb188a30cc6238bf5080203c45fb8c350c8e2f22078cbcf17c603c45fa8c3301c62f5a078cbf117be2fbc6028c1701e230aa223c44717fe114c1d98c12889b114c1d9844d182e30b40058c468dbb0edc64743bd9946328436e8c91077a324a36ec3cf18c211dc242845b876e32321e7c45b0dba112c61683cf089a306236ecc430896309c60f8c41186a2b1c619444b879e3054609840107a70ee45fd43cf8772111c60043b988961b7436f83cf07a61b6c1dc46df88062f3236ec6bb17b91b6e5cd85d517391b666a880071aa51b5e6c580051b191b5672d83f91cb11b4e54186d31d8627ec76246d394fe3b0c2618ec48da33b8c3048ee08d9f3c0c1c38f0488a33c2c0048f0c889b111c60284510d760fbc5f04447889a1b3c20184468d9f1aec5ef46bd8d621e1a35dcbd701322f6235ccc33186a1a5c34883728d6f371c6ed8ddd1b9a373c6e08aed1b711ace1b9837d06a51ab614882cf04d91a862db87268d3f1b043a1429f854a0a7c4c0469d853e0dca34ac6090a451a4e4408a948d1721a443985c90cee0dcc43c8a948d1321cc43682a50b920dca33bc8770c9519c630087908cdb1e34540466b8d621e32325c87d06e519264fa89e68c8b18ac2da85ae8c5318a4315834a86430c8454145138a260d2a12bca8104b6095c3c4425f950207d41b9825f04ce1e22321c74104b207d41b94625930e2ce44c44623915a2a12310c7851501096639e82590e81187e191831b06a5152640186c50e79023e0478352867f387c710859911e22a12184c7f70612152219dc33b067d18764f18b3313d5147e28f8a88814f0e2c05383908c3729fc0bf84b1035518664ab89590695185e3908a7e8c1328e454045f38d020dca2f8c3cd124a198a2f7c11306a600dc07045ed816e02e419745eb885610a419745e9950a22cc59c88b48bcf12b417045e5915e2a122f1c6930d2a2a522f0c9b9136a26cc4db83730d1a1a3c54a45df9d5226ec75545dd89da0e342edc8ed11e60dca2ecc917164224622ebc95f13c116fe47688e911e60dcc3ad8a948b7b09240b985068afb0cb42be45bb926224ec54a45ad8d321a6c54a45ab8ed21d9c54a406d80da0d4a2d4c9bd13862a522d3c95d12b60d2a2d2ccbd19a500b60168a828b4722dc54245a193522cf44d6459f9da20e0c769459d95ae08822cdc4170a45166670f83a11c41165e196851e8b2b37c470345939cce0e0473445899dda16222c8c249020d163e21085188b1b2bc4290458b882e146a2b5c56b1ded16262b58ef48aef15dc5424587936a26cc54a420384062a042c2c7c30f79160e1c18a928b0318a42fa457d8a5e14722bdc6ad06e515e63ba86a28aef0da4571836a8ae71d343a244799d5211e4755457190e62c44438456d91c62a522b5cef1070a3bca2afc6350cb9155e0fc821e8aab1bac4f645538c5e24f448a45518fe22a022a7c23904c20dca2a6c73d165e1cfa2a4c65d1636196a2a3c24706e513be2778a848a6b0e142aa45318a3a2a22292c2c105760cba275c2cb09d5144e363873c8a1b0dec35386ef0d45142e1bd82030d921a8a283c22915b2088a281c39f07360d4a27fc1d303da1cfa27ec86d167a21c227dc56303fe064410f44f9941a21a2276c8d909d913de490891d152913c61a38349065d13be15488b309db23741b944eb858a0cba03cc0790f0d10b620b842d146e137a089c11102260d4a274ca3b0a4113962a2851889bf20a44db8984899b2234447834a897f146425dc3430682) (ReplayFast.packedGroup 6 0x233644083729187285c26d8868917f28144f789ea917b2a0c258803b05bd22de36187ba85f30be454a41b194fe06ac56481b084ff2a1413f839b06d922d641489809167183433f867c8df328541f746f58df21bd41a5417b82f60cba458c3ed01660f0a321c86910da0a84321429984da1a8414c886882e305c43a348af8df6284c4f048ad85c22b8417248ab8c0619fc33045858d861612454c6af06e50aae4c482ab1305229e3578788914b254c4aa834a91432a14302878b04961da244ec60d0f8a226e3de8b2d0f71106e4a9841a911f26dc446c9b906e5106e41387a08833106420d481d84ea09b20fec29704d901960a381ae80c70194031851883f707f40fd832e902707340e8850282b305643a34811884e1094197480f839a07441a9480d818e0fb41e1480794fe00e40e881ac85af00c40c7872485ab0b5416b832e8ff720f43c847e9950624941ec8a848f9f38b471785991c2637d46ff448d9cf6393c24647cb9c4a38e23d7cdfb1c291ea66fd8e0e8f4f374c6f44701882a36f2377cda91b791b666d48dc28daf1b6436b46db9a1e348a36acd0f1a511b4e6728cf88da3339467f447b88f6334a367cc97195d0ede1db8ca88d8f325c65446bb8d8e1aec4098e7c8d8f1b5474546bb8d7612344088e508d771acc4078e3a8d6715e44068e268af3122c4038e108917122c3fd8dfc891711b43f48dea88db11143e78dd4888b10543778dbe882b1054222846d091635d220ac4151b5511162bc84450f9634ea2bcc5790f5e34922bcc56f0f5234422b7c4f30f4e33ea279c4f30db6339a279c47b0da6335223dc46508f632fa232c3b708ca32aa204c379002612d420443b788aa0edc64c402b801e00341ba804d0a4a00aa191c32310f6221418d86b287fb1d640f1870086f71bd44aa837b0d8e1aa42bc408587fa021202cc3fd00b10c9e279832683e715bc0f943b987722072201c3b91846100c3678c3a88ab0ee422a86bb1849167e2cf86d09033167c40c4817902e2062444cea71d6d221e7528eb690e33a9c75a48679d4a3ad242ece831d2d216e7418e9490b3391424848579c3a38ca42ace1b1c65214e70e8e3090a3386c718484f9be23822426cdc91bbd212e6e58dde9093372c6f0484788fe36d2209cd2f082520ce69884129063341c68d482f9a0a346a416cd071a39208e66d8cf090433374679400b8016332a40fc00b199120766118454877320741dc8bfc903b2fe460844519df61142242cef908a111de77d8efe88b73be477f40b5816a32ca221c0b51961002e05a800b19690f3e2218c9a816b207422d848508ee02d41e78c62903b110c64f481b88863272228cefd08a115ae777856a8da33b7c36848199dba1b42390cedb0e41167e760859e902f3afc2cf46b59d7a1ad240acebb0d691b564098e788923395c248448f9caa123a2c9ce530b261b5473045938b2639ba409c8111026393436a8e5c9027164c73548119c6e203e711880d9c1a201e6fc87fb9bce1fa66e887cf9b761bbe20a8da688ff35ec23f447d9af211f223acd7708e91b5e6b9846c882b122c37786d71ae210546c046d78dae363a377cd991b35104e6a0841288af34fc22b44499a7a112236ccd390889122e3e5848b0db234dc3778d468db31b646aa47cb9a421ebe68687a999ee1e9e67186db99a21b4e65d847b994e11961db8c9488ab30e420143b78d9e0edc23d846518b630dc22a43b7876e321a367cc210d772fe460643ff971a0ffa254cb8b07fd114625484510d9e3c22228c4511e2112a625486bb0d9e3c1a35dc4511e1d167e2cf8ecf0da63b222cfc59f1dad1ad635a8ecd0da63b1a35ac59f1da9124624886d51cc912462c98e72891f123c36a8e62891f164c738448d891a1b5472f448d8b2639b223fc47f091a10546c4448d8dae365a23fcd991b4511f623e847f082a361a23fc6d71b2911f66cc8da088eb11d423e84151b0911f636b8d9288eb36646cf446d88da11d420a8d8288eb1b5c6c8446d9b323672209c41308da1bbc6a7446d8db2357222bc49108ae1bbc6a644578db2356a224c48f08921bbc6a544498db23562222c48d088a1bbc6a444458db2355a221c44308fe02d462f847488870edc6454403880611f4236845718b9100e1db8c8887ff112435d8403088a0ffc22186da8d271ad4540468b8f821f143e387c30d1620e41b985c910da19dc3494645889a0d2c2e786448b7f23c42df44bf9512150425f47a39512151425f46e19c3e388419f86e08f43000441f88228d5b05fc22345f9950a180c47388b28beb0de42fc85f48d3f1d2c34f46a180021ab22cdca7f0e9e1a822beca890a5e166a291ca89065a14bc2be8ad90a451e7e2be8a888bc70dd432245e1936626d42f185e0827f0dec0c2815b027d16061bc8580840707e41014405852e0a642024431886229fa205c24508150d16544834509c91e3e1c88ae907251e361ca8ab5071d15d632f8b150cc9156e540878f162e1e32257c3cb070e12bc2ad85748a3b2a242918ad90a3902ae1be80aa8a43148454445198a322a223ccc52315111e2e3c58a808f131e245404007800e205a1b2c36515091e4600088228f0f0e0c5164785870a294a3c1c00510b51e061c385748c4f0df4313477b916a2a123bbc8b1150909b6000826c8ed322cc54247678702253a3a3c37b027d))) (q (ReplayFast.packedGroup 6 0x14d22f3ca830956179a36ec7e912462a0c36e8a8483d307940f48a929393024c0384719815a02bc1974487890e0d4c4e48ae6815302a438c8352962b2b0c7484b13853a1e32588c097160d0da656f8368961b180c1b94b09908a1e32583c39115ca0e3a141c28315052c163558372960729fc2588af095ef0fe41c54af1807606a22f3ca83057e179a574c8ed06e52b9e001837295c72a0c1eb88bc95c307940f4839895bb093c3dd4ad7939a1e0a567c69303592b366dc8dd91b4a1bba084c111011a0422272ca8903f213920f1ccb71972078c0f583528cff0fd404b838a8be719fc2f94acb835202040d54ac9822a045c5494aa186560a5c40e40d581aa0d4a54bca7f0d6227d438d458b951214bc2c546318c621982547c03302fa06a21b1ca8506c62bbc1b2494b86fe0dca2d1ca850b461dda254c4a91d462224550894a947312a45478a971bba37bc6eb8a3892df12a45478a9712dd2b1e254894a90b32a3c42c448d952e2a3c24646bb95222a5c54783ff133e1aec74f4593951e164a40dca9110351b5e4cf86d6882b2a444cf83ff082a370a23ac99f08e911f64cf847c908f267c42344439522110a1e7ca91079d02d654880b489170ffc4cf8a910916383a222ca91133e0ffc222470187fe2a444cf87008adf2a441ff856e8af30ffc4cf8a910af111b61ff8a91133e11b46f443b787fe2a441db447b95220ffc23d446595220ffc232445595220ffc22a43b395220ffc1d944f395220ffc2798cfe9047002c41148218016208240bc4a9102d167e254859e903312a440c46b589521ad240ac4a91029217654b885c90b72a5c42d448f951e123a248ca8f1c8e1242562ca971cfd2b0e54b8e80957f0a5c1c54189830a0624197462b8c561bf41e04aad8322064c19747d993de27cc54a459b94fe166c2db874f15591f5e3ec87d706e52aee14e838a956f1f141de4ab586e6223c41c89aa95670c3c2068a92956329fc118817f03512abe1d280c106a52ab65928616955337341918dce94cf248c53343ad8ba6285443443a5874a0eb45494aa785860b241974aa582f2111a343cc350d0e30ca513ca851bee16645134aa38316090e12182269543177c7584a9f848a02c41124a9d87fe2a4423287270b491706491863912250c3e1878311152516ce2e085b307812a6e01d84bd03652a363da8b370f651dce3b98a80903f209c4c1400b9522207c54d8ca515322a340054a9b8886002a54cca2119212a5e73a895f1ced2a4662b869318b112a65098eca87ff2a441ff85b909512a4653f8a83095200fc1ff499f933e2a0a547ce4b07b23922546c3cf016918fe31f861108952a2e058824913d92a1e058817d14dd29f60bf8a7b89a6129a53cc727192529d611b89c70a3500be0be802e94e72a14302894791e6188a032c1cd00c90f861f083c28aef02c44a3427f8aee09fc1a9464186960efc32085cd07810a3e1478a3d87361e321c4ca3d135907de1a586a9077e2a041a58619071106960fb81a5069529c631f86410695252652c89488a1b0d2c2d386c90a190a6e2e8829a94df0134017429b84da24b414d8a6d942621a2017c02f0e490dae1f5860706d529ae34081dd0cc5197e589865e94d31a0c3428a9490572a144158a678c0e17922d1cb150b4529965308b13114d298e26a84a68b0318442c048a795021f0c4534a6195021f0c357866c94a7210c4d84a5194060bac4d74a4f9426174c4344a4d82fa29fa525c7f90fe2088c0b98a7e84c3146c130878a925b0a4c13643d9925a0f64541492d925a2a12471c0330e49095e540825711c502260f881dd0cb501ce0448072947b0a944d24a3b846205fc1114a399bda25be7028e1712dd265e1218996945b1d2c1b94a2b9d623acc23c8e991d39209641287908a6712e42994a2995021f1430283b88fdb2a043f687c10ab514ce2998780944f37fc201ce131c510ee6540878916461e2a1d9c3b90766100a512c2eb1529271e11889c71501288e6d68dc08ecb32dc3b28cb88aef2a1403d839f0aed288665b81d51971287e70f83b11c41286e36089ad04d21d1250bce8d1d39281622d848493a30fbc36589d0940332dc3b08cb893ff338467449fd8d7e1d1413387bc93f70924111424b84961ef22edce1f0bb63882125c21904221da210ec24b043a1da24fcc23f044527c64368b3b10dd27b61188173044511ce65b8759197111c6239847093d31b2c50783ef13a307243a2496f90ae1f3c42c8e4110b6123c4b749bd8f8226f245bc7c3116d271e3588a7e938708c453f82370cd62a024e0c2650cd926f63e38a949343385c716407380e601c24cfcd6d050635ba4cec249132f062c10f4557848a155a4c8c71b03b61c7a4c7ca0f07dd25be4338e8112963a444a7cea11d6125364218a0d10e5252e40b88150ad61c8422d858909092526508800888e311c45494947846216f247ac1f911ea2c6410149458f8a0dca372c6e50dd20d2a4a1cce919f924ae2e58a1310dd240e2e58a1310d923e62fd844a91ef087c566822491eb1afc471c7c30f750976135825d0f75131e26384a691a3181c3f8865c919f1bac37f844714fd08be117823d0a0d080e35f8202919b1b2c30a8a450f651f6e28d821d0cd91f4e441887f15290a0e41582831509192e32587d70fb22332325c7d30fb21f6c3eb864b1529) (q (ReplayFast.packedGroup 6 0x304e3318661161600fc3fc81a8973f0f145cf4bf3875623b45f94c11853a152c33f4c0f873e02343c74c0d9b9a187c6e74c09812e2bba573cddb0d6e37346e78bdf1b5a21ec5738c078892344c6934c059b9a12246e74b778ffe2dda601c32d18012bbe1c58aef07193006281828f072202341a94bff85fe0bdc1714bfb92462fea5cdc6d917352ff636589b0976b1c4c5da404d8baa01344374bfb8c0e22e22c9cac30b262a444cf83ff0d6638fa224cac308911b5e56186d688af2b0c22b4833958620ca209cac30825111656184448e032b0c380446d958611b25fcc5d510dd2fce4a583528987130c5414bf18f861f141b94bef86560a241364bed87ae2a125f5ca0d13d52fa620c84ab094d2f9e74c8b991d42222456385df1d610316062804b0e4907ae294852d03a500d601a81eb15bd1e062968780932f158c4cb4be590061b2c3068a8c969b284c5a6433186622254542405b872a016c1c542d586760cbc16a81fc97c70f1c19483c297c329fc01d8ab096ef1f9c3f0416b82d6059c2e98bac92b325645be49ff9a2e1bb438289fe95bb014c0834abd8446167456e4aa38b962dda3ebc7d71501265e5518abd132d1dae65b876b19712f7e6e688851b9d2d8e4c88b630e3d2f762e88868968b26945a289a697b7200c36587be97b33ab42ef4bd78ff222d25d0c5cb0e9e1d02586cb0d1509101e51686b1080d2c3658684ee973b17345ce48d9950a23645d04bd58d561f0c3a586e297a7091447b44c3898627d453f4bd195122d6c54086090a5e299a5e7c23114fe28dc3fa4bcd947e1f1c3db4ac39a6a1fe469940b5958602d456a8cac816b02d46624ad5996e32e456a8ca4979737946f18331112a2a125e4c635085d260e4c08b4513050a2e145826c978f2a0c255827705bd2f160c18a6e97871c6420448d38132211446983f50715074e0e981cf1525112e2fe844a97832a543e38a310f152cc64f58b3113c12efe1fd8b6f0e8d2ef664986cf14fe33046618a21194a1b1a2cec59d0445249654289250ed12c660868b1897770cb45ae8b1915092ee65208008976f1c545dac26106e52ece523854113492ec6196839907252ebe00083fb15112eb61df873c9757174c5ce4ba99c5238ac3818e0b0f51238650985548adb23842b64ba7941e15325d2c3eb0cc92e8e3658a0f13492b6e56d83c0974320a42d145e382ca178a5cfc3cb15252e7640183ee8bc711342f14b9b9bae1c2c5664adb807e2a0a517c9f5141e155245ac2211582089a418ca2f0f0920b6418882d1a12342c6808adb19e921765b7852f0a39216e2dd886c863307e454f42f986320be217ec98305fa261a3a6c011002e0cec14883e907151c263a8874d0e121d2c27b8373139e22d2248c49110b911d6248885a8893112423a444388863312561c0b5198d2176561885c97332b0c749447f8b26389471f447d88fa267c23f8db6972f11f46d94ac588fa36c22c9c5931589123e721848e819b032c0664b878b322a142ed875f0eb61b823fcc7f9150126160b78984970718645c34b61802a2e0a0b4c16916c1271e0b28161169d23d63b988f491432284540406580ca29fa11bc231046e271c38f4a6f815e29ba550c231046e271c38d4a6594ca2a02525c7e7149529363f387f90fe2293411148cf8df6233a16bc2cb05ad1026006840882c705ac0b14337884a0cda211c2c508462a82244c87b0c3e22144a544878912121a017c0b9005d17de3b885f70c16112a299c3d50a6522b64568a828837224420d4a778ace182428f47df8ee606043ef821e80ff0fac53b807e8d9f206c3674801849e20042834b958b0e17843f786609727093c1228a8c83ef07dc54044b9897212cc5494b91825a2a4a5c7ca890ac6116231ec5eb04d9176648b85d90c7a088a5c6c37506952e2e720848e9713174c39e405180a21c925c3c34b077e1b143b78b7c970b07043314b83902224b25c0c24f0492284c1df8b7f8ba2190a066c0cd065d261644786af13092a5e53f85b5152d2df635486a28c5717343154b7b936e20ec4d44b7987120dca5bbc74f0e852dd651a857e96e7159c2b2891096e3058c1a54b6f883a107c1974b4395022d0c28d47f595021fd43588b4314e92db62d883c08a1b0fc41e1416382ce058c3b7850c96d702f4061832e90b3216442d4b5f96be0c845494b6988ca11ec2d28a2119492d9e7148b65958a38f42c9459180a61642585c6611616198a516c74f14592d8e1348372823f30d408f8c32864337341908dce96c31864413879096bf373c6e6831f15052bb66e68aed1b9d1f2e3e5848c96bb22541968a8496b72a2422c8af30a412d6649e8b578ba621b25aac7b916521eda47cc7710c2623e25a9c63d17ee0ecc60f86870162302c22a443f941a10fa599c6350bf61dc45994b5182f205f41974b4f941e2d361df89e096971ac44fa898296872cdc3104b3d99ea1c1467e8d129223246458e891094cf299c5424b3b95021f0c1dc4b39912e22641a54b339132184c2254337866e09d415d892c965f064c00682cb00622c6a595c03105bd1bb668c86ed19ea33f2592c227157a087a591c88f13592c860618724963f108c0fe4b1b865e17b439246e98ba21ba42da83c09633248c4894b17817a2722573cd090fae342a56fca7f046206aa170ca8305c62b7c1704535875e) (ReplayFast.packedGroup 6 0x1562c4852f0a56142406e826d0136077c0f28095039e134c0fe828909ce0d4c27a808d010a016403f80ab06de015206eca8918ea022c0ff80c701922a043038a830926248c24f849d01a2304c12d820f036604bc0618b6b095e307c6d28d1f03f21c1467a8cdf16a6206c05a8c8319da340468b8d2b08ae2b1471a8c0b042e208c4178413108e3b6424c849b143a2a4c5af869f0252212c01c819f1866324c5de8593190233ac3698b3d0db61b5436b84491b5a1adc36c8c7f1bae213c6428e0501ba0d0426940dd9b721bbc3d38e011c32215c1a0826d023a0f4406e81211bea387c3d78e2d171612440df8ca50a9e382c0fe8289024e139c0f184f5011a2a4208eca8305ce047418f8001150209b4422886f0baa041404c842f0a4119ce0f8892a8cdf174456d458995121264249849d089e2c041a0826d0a3a291c4a884048a9f222c49a85d88a4317440fb44d389321a82257c499093a2874337867309760a62068c0d1117911e629584ae82672a24293844f02661472045c25b150631d424c8493093a127c24d8521088e23dc110813d01162a043fc82330c0e24945fa8a370a36248c34f803f0cba18e4354897f021a2f42093c127024230cc70f84451c521ea45b287cb17323a3c7518a2b111220642b58a050b121c8435a854f09a611e46dc86bb1d59153e74c8e9d17b11486064825b18ea126424f849b1246148442f822d11691486544813d02722c9411387350a422a043fc88950c1214bc30386610cba0ef4154854f0a35217e54d86931502181c42f8c75093e126c45a4a9b9246032454184990926127424d8bf515361fe411982311502181c32e8c250d3d2a6e24d8c75093e22d21ddc7210b11096e12d8a810c0e1a4c54d87f907752a6e63a8773093e126c45a49258d26088442fc7f907751a7e16f82e302462e422dcc92311162da21ddca81168628da12dca8909361dcc24c8b5b0a5e124c63a8a81146e181c24e849f124616e44918a8909361dcc24c8b5b0a5614bc2498bf5150228dc3038a83093a127c50e80c915361fe411682310cc219740ec8c2505be0b8c1dd8123025a2a4c26c84d102721cd444a8bbb124a0aa448b89df13b6091c1b9825b0d82217c3a1869f18d92a6e24d877318ea127c45a45b9888e08843fc85b90ee6127c24d82210ff223dc045813d088e2a2424c8b5b0a5614bc2498bf5150612740968a9302460b7c01f865d0c722d0c60a85e512fd16e61718c6b0c722d0c60a85e512fd06ce54d81af036616e44684bf59512149c22781330a412f9e421886a9797135c1874b698c5e24e448b4ac383522c0c6104a9180b2015608285d500a9267e61f8c1a8d6731245f34593987e2fd45b4448d979630fc5fa859287ff2f2c5fa8c3f158612344cf83ff15221acc71c44a9989212a251ccbcb189228e254ecc3f17ea2a724b7cc4912dd2b1e6248ac68d772f2c61f8bf515861aea3d3cbcb0f4d105661f8bf515861052427cbcb109d16565e5859489172f2c5fa8c3f1586122a380cbf5187e1c022b7cbf5187e15ba2bccbcb187e2fd4561857888db2fd45e58c3f08d90ede5fa83b688f72fd461f847a88cb2fd423243b397ea0eca2d2cc3f0b4913ce61f8bf509e5208e61f8822801730fc0058cdb19e515ae624856a8b1331242c44c85979637b2641cc3f19b1320661f8cd698ff2f2c6f74c7d95062e7c16f803f12461972635ca8318d60b9a63dc2e707b22a0c62d8c2105c531e60ec865c98ef169c36489a498eb2a043b687e714ba18ec37d87ff0fc131ce54485270a721e62638c0410e4931be044892a98db1d640d64c6b87b23082634c6c1137223324a2c7c31289319e4918a5d0c76244a632c0330055318e1ec82de98c305143a34c5f948a2e8a062c03301891cee49182a884cb297439d425b8d82096c4d582650c41221617b88851255317652e863b0fc1096e12d826b1355316e54183cd1179111661f8bcb17ea11143d38c4b08d92bc654184c313ea2bc453f4c59927a245262bc6d318ab1b542244c5194fe00ec6284aeb95d60b72629c3f912720e32628ca7f028a313e25e81a8989b27d44f34be989d62fa21f9c3f307a5055e0ab81410e8d312e5768db898933ba45238eea904330fc66c88208ddb340c37649c184d62702623c735188b15045238ba28a9f07642a74c4383422a0c56d84bd05c53106542888b12461da261fcccd0ee6333a61eca890a5e0cd422c4c3b95120cf44f8c5450e691dde2e889f08e6b2a243bb8518862700e418982e08e671ccc39a838898732c547504c379512105c618ca890a8a1e7a617cc2505bd2cae1eb8b2a985b1fbc0034c2b936e262a0bdc18302f530a637589e6984f248c45c45e78db61b5a01bca8306a600dc2f34c258b7200fc53f4533846614ca611c24516d623da610c03f0cb91ba631c86e8983b285441c85d110dd2ae61c98ab90729306e5fa872714fe078c08f8b689833091406388f6845709140bf82310162158c1154bf7927e252259cc34b16721e4222ac45517eb2fd40648bf68b2f15142cb4c17927a21d257ccac51b891dde57c851e8d0f2a143118b410eed115622a83b30d0e307a60aca890ac61dcc5ae858b150a2a043b7810c971f1dcc5c74b3f941e25444f347dd8ff21f7445a413f902204fa466c9ab167e26b2023c8031199010e023804305c5)))) (q (q (ReplayFast.packedGroup 6 0xb7c1718123150206cc34f40d38c7218d45408a3703ee02ae4138a66808701fc4918055151231d40458a810c0e07e412d8a830932124c24e849f093628740558c730266067c09386350c72169c068820f025205440aa813b027a04e42838a3b0a3a15f43fc86090e260984021803307f600045c140439502287416f83dd07be0c9c0f282e315061c9402182cd108a210c584805b01a60ad2166c04d18de085a0f2c3fb00022e0a094ca8115061a7c01983fb00022e0a093c07f093e1274249849918ea2a24045805504b602ac0cf813312462a0430382011506126c0ef83fb04da2114144812702a205240aa813d0272141c51d851d10ba1fe4304865d18de146c5db8c250e2e2b3c16f82e3009e0f7443d83df064e0c92093c49d09322a2463a808b1506096c02a807f015604cc24f8493033e077c1fd826d108a126c63989231502181c50e82cd007600fc32e86630ff21fdc3f7822303ca3114093852b0a39049e12788450d9603744d28129148228fc1c08127152a21bc17685d1038a10e2166c49d09322a2463a808b1506096c0fc805500fe02ac099849f0926067c0ef83fb04da211424d80d10d9631cc54082e30d3e2214119852b04461e641278a47188a2e4c45b8abd13b625741098373163221ec60e42b589120c9210bc87b06e5083e3658a89046614ac1118799049e291c6228b93116e2af41c4883f04260efc4e8837283cb276c4ee895d0cde2c620efc6cb12462a04303849d093e126c50e837500661c942ea81c50e7a1d0c1278a3b149a0ef433087c50f861e5c3ca81e1085e0dcc2d38732838b277c37b8b18833f016435083fa8267126c24c8c751512096c0458055015631cc54086070926127424f8a1d09b2067c09981c507f618d431c800104da169c1a5884501ba1b242de8bb30ff21a5428d8974838b136424d849918ea2a2402a8c73092612740e28c75151201544918a810c0e2a0c01d803f0cba1fe42de41c58d3e08cc2de419f845a08f41114133950600cc392869f038a08cc2834121911624d448b40ab80aa2a2463a808b15061264249849d093e126c26880ab0a8207f428e83fb0a5600cc068869e80ff2a2419e8c7515122a0c090807f093a316c02a808b04b61264249849f093604cc6398a891502181c54189230c6a18e4483890d101a03441e381df027a04e4283851d0ff2182445082610552067c1b941df95022a0c34f8033175e2e0a03fca89067a01fa0d9c471089e28dc2f486930a6a1f243c4419f8112240a099c4990926127424f80590d420fea090c23308f1034611689f880ff127424c8a89011603441fd826d108a126c24f849304b62a043038055010a316c541892300fe08040ff849905a901fe639807f0ff208b41de8c7b0cba31bc3e287c3025a30941b98c7d05be21ec09c83c70ae2147448086090e7501fe24e849904da28744918c5b0c0e2a0c63a8493093e126c1118479027a04cc09e812d02420fe403f83c282432114439831f024104ce17182e718f600fc1e287f70fde198c4a88129908a2e8c06e8a41147e049c2b885bb047e160a093c2cd1449048611f8a9281a3124c24e8a8300660b8c09682df07b2015424f87250baa287424d849918ea096c0458a810c0e021462d80d1045a08fc11140d181a204f409c8a4d0a3a1974330860903b22edc41c887b10dd03461e283cb0932126c6398a9281572a2429385370f31021654480590d420fea03fc23f173d016654180330e4a0bd417140559512022c0ff805506822daa02ac0c90116083c063805900aa051c349849d01a22a2412d8a830932124c50e81211512022c540849d01a2016424d849f0192083c063892300aa1a4c303825b0932124c531807f04da21140428893012a276c4ee85a7122a24ec49880ab0fe206fc33781aa82430484000826d03fa211404286cb112602541df85a70dd21744337861b10de1d0c1718759064504860ff8b6a823b16646fa4095893a1264136884512462a043038a1d023a24ec49880ab0fee1fbc04a89bd0f8a1f0c06e85a905d60dcc43781c31709047624e849904da21144918a891502181c24d8a1d122a0a6443989df14aa29640eb850b021a068432e86630fde0b3404d87890c1228c43cc8a95148e294206ec84513562cb420240ab95020ef428d865d0cc21f043e287c3146a228c44f81d906e6026c2d4878281371f143e189bd10f20dca042c49d09322a2404580c900aa1a4c063892300b201fc13688450002126c24f8217041e0344540860704b628742ec8913127624c44ef8a5513b6142c04a87c10f8a1f0c4de8085085e0d2c04d8c430342220c437409b8cba0f043bf809b055216a42be8a470809026e33181c306e5025654086070f1228da042c79d0f36269203fc1ff16d501660458a8900b20d040458a8903fe2daa02cc4990d4207fc5b54055893a0344045820f042e03245448a810c0e07fc12d8a830932124c24f8a37018e248c609805509ae134409c852301862dac25d800104da211402c87f70fe21fbc0d4867300fe224c1df866f03ed01fe24f849b143a176415a86cb05521da4489824713b60dcc5d189ab137e0be202cc51b0cba1c5c561405581922a240458a810c0e2a0c2498923093e12740688c13041e06cc0978217040207fc24c8a1d01862dac25780551512126424983410265) (q (ReplayFast.packedGroup 6 0xa9e41c887b10d50a6e153862285331de4284426594ba1ffc3f04025804a29fc13287f115010996540802514fe181c09bc137150108765648106826f28dc04ac6b1168500fe53f874f0b6e185a012c0251126224401f8639008500fe012889111262a2444a809512461264249849d093e126c50e8a81026e00fc04a8a89026e1264249849d093e126c531899d0b7a2a2c3b987f9099900fe5c183bf0ba219bc1ba83c105be15d436583ef007e160c12787f90a0d04de54080251122224c1e483b6804b009431a86390836010e5c18a80804b106c01289231226276c4ea89df1502319c0218a37012a2a2424c8493093a127c24d8a1d07ba04dc532821d0ff2088c2de824f07de27442e8826506e508765408a370c0e248c249849d093e2d0c10e86930d622a0c1188b02851328dc41482b117f509962fb8b82826f1dcc223829a812b2a2449184990926127424f849b143a03241328895112622445408607146e11e406180b10aea254409b849b093a126401282651512225406488931122248c540860708e211e4061857512a202c451b8493093e287426c80950c0e2a2444a89230ee61f7445a851900fe12ba04ac8a7099a1fe43f787f70fe222d41fd809504da1a4c35480dd051206bc08689b7136626d440785bb06fa149c14c41378d960efc5c185d10cde0fbc3a183c105c60b7c40281db007e229c2668ab50c9e04dc473893110fe1d9a09bc9510ff21fbc3fb88b50b0e0ed201fca890ee62e3c45a8519026e08b409c803e8a4f17141b944cd92a22a0451b89230926127450e8583043a113e596844e876b0ed41fd44af8cba08cc01fc539007d11e654083c9076d11c60648a890932124c24e849f0936135c35083bf17060dd41db8ac101620fec11385190ff208cc1168539007e19721dbca5d0eda2dda132c04309362a240128265124603245408a370162030c48b89311226276c4ea8a5914aa277c24c8493093a127c50e841b07ba0a6c10e87f90fde22d42c381ff07f612ec58f83b581ba09b210eca810c0e087432e81d9176d0a6e5408a370c0e248c3b987dd0ede1dc45ad821d168619741a586af03b206841b98adb048e0b7c1ad85e8807f2a0c01f869e83bf32941db41bb927a245a09dc1d90cc1021651b83b4804b009454086350c72106c5c1402595120cf40428043018e126c5448471150228dc30384af0932124c24e849f143a149c53281bb0b0204ec063847109362a2454084af0932124c24e849f098a13440ef87f90aa20884111829b0a8215d428e8a830066238c0d5809107da203409b802483bf126c24c849d0aea031c5448a810c0e12bc51b851b0d521ac4042871309a2131424c8493093a127c50e8375099a150428e851b0d262a0c0ef803311c606a416f85d5045a2e7c4378135161104ee4a886cb124614d42c187f90aa21fbc3fb8223049e2a0c2c283fb04da211406e8ba3136a29041f685e10b0e2f8c23c893117ba04342fc813a8b0b1b2c5408a370066238c0d481ab0baa1a4c39f878909be1d844a2458392a22a0451b8a650c0e124c24f8a1d0a361c4c34986b115062ad45f08c7918250a6e2c08935099a0dd414d83fa8b031bdc36289588aeb2a242a081fd09a70fec28c44cd899a142426941bb818e2a2423881bb0ff216f20ddca1d093612742498499018e2a242578471093e298c5408a37133a2544303851b0e261a4c3588a8317c206ec10e83fb04da037444781d90a9f248c32e41bb8066238c0dd81ac8a4f126424d84e4810b2a2419e849d0932124c24d849f14f6149c36580c708e212bc5408951143a248c04285358c0e111c47b82210a32093c3fc8a470f76087432e838903b22512293c49f0936031c54484710aad14464218c5e8a13184c2254471895e2a043f386fb0ffe31721dbc3b708e1134e2698b82895f2a2419e8951150212bc3b98a89018e126424d8a1d0a321db447b8c450ee21b2c12785088a1717441e04509907e2e0c27ac5d11759134e30c84d289cf209c4ab87fa89a7209c3fd44af9502126c3b980c70eda267223cc7d3038b0b9c17181c515050ac6158898a8757387c1d58e2088e3169453c8592889f05d40cc82b4880b05bc0ca82b487bf17f42c043dd905230aa1c0c827107e1e421b7c8d916190c9e3018946864b209c2f242f9854a049a12cca8102de066c12c824f044e2fc4176c7f90c410bae3ac876106e5087610e8a8285ab20fc1df42cd8b8a0f245b6834a856b223c4d785a110721b0c1b94261948e168212dc25b0cc607040ed874084b7070c0f08740847b1b0c2d0423b86fa0dca10ec575184a318c330420f8fee1fbc54a41e5855208741b941df9506098463d8323003e12220e2c03f0be100b60168c70836708b411d8226833f22741b940418e021e9a012c041004a03dc565878f014e0e941a9415198ee0d2a09ec693035d04ee439892b12021cec1b941338c221612094c63511f1049e4378b0f10e5048e51b8a6481a72324620408b8ede0d2a03fc22d047a089a02ac7710b01010e5448c75093a127c541825b011607fc02a807f008622540938a890116010c2848511112a01fc02a81ff04b612ec19680d30926127424f8a8300661c942ea837509aa126426889231502181c63a849b143a071406881230466088c12783ee824f12ec19680330e4a012c0ef80d28247) (ReplayFast.packedGroup 6 0xc6e43d831b0dae1c043c186da8b2f07e42cb479d914225443ce89e6929f26f43c44901840207fc1fd8b6f120125263fc8b429143248c4f089130b8218d42d3479d94b2106c5408a3712a2181c4918253122e24c436581bd0bb215463f78b4284a718d431c8042837b28dc4bc896914ce2fec4d689ab065a25220dcc76f0aa10166544894f14fe2a0c0dc81bd03fe080455383ed15b2031c5f186ff00b228743b9892304a509ce6058c9311421694002899e84a7031c540860712a228dc3c782a914ce27ac4bf89050f122d0c4a287f90b7a088c12785cb0d96240c10cc1f50e7d06f66d28d1f15022a244a781f919be29fc37f81b900b2276460f83b3177a32046748b3d1a4e11246d68db91c6a2a0c67a8ad90ee63b647058a1d037a243434986cb0dee1bf44918a810c0e254451b841b0f122d0c1df82730fee19343fd844b122e29643ce8931145506f66e08c0b12462a043038da50e0a324c1e780b51906337c6768d011a2e34ac22b8ac51b8a0ecc5de8c8119d233f45738c7f14fe2a0c25e86ff1d72254451b8a650836289438a87c50ff21e24349897f04a606a45fd8c25048e08643318bc9037928ae2c389ac9437324c53f8a1b14561b5c0ca81990db61ae42c986d294572a0c6498a7f1436375c36b8dcd1b9e1b6c24486d3023e164a0dec1bd0695289664983cf016a20846418ced105a104c4238d011a2e34ac22b8ac51b8a21244278a7f042e375c6428e051c2e215c3e78b8b09221acc5b2811d0f4e1bbc36b86db0da6164c61a8c330d961a5c55a42179b9a373c5ef821693b3221449e896f877e256641f83ac8d93248c3644059950612f40ff82010a4a01641a0841d0c0501660ff83fb16d60162480c4bb0c0506e66d28d1f15021c1464983cf016a320c66f8ced1512253c0fc8cf51a02345c6958457158a2b640ff82010ee63b64410882d0826211c5418e991c1629fc75c8e85146e177c4ac833d154e0fb406383c3076a2f8c3f48c0b1bea299c3038a6508aa20a44138bbd0d7232046748b3d1a4e11246d686b71b8e31fc424884f1c06385c42b89011502181c442862f0be606e40214901983e164c36986db0dae286c6428dff0f9e384c23a8867158e3ac47508b15091e04747148a1f0756078c2228ca512020efc52589f892b338d42ef8a81146e25447428da51a3e1c1464983cf016a320c66f8ced151207e467a8d011a2e34ac22b8ac515b21dcc76c8821105a104c4238e991c1629fc75c8a6513b2307c1d98959177a274c64083dd19d21ae459e8d27089236b435b8dc718fe2124427896f190a106c50d86d70db61b4c2c98c0b077e15dc31a85f7194a0dcc3638a24837306e43314a259402169250dcda517362a0a4ecc9230d9126fe0008400931b26fc534494f9512253c2b389d313b21bfc50e8a1b116a1fe45408607151228dc5a1897f12ea299c1968735148e263250dc9231502181c37f8289146e22d43fc8bcf1686094c20d89f9069618e4502c1b90cb927e654087710c6a272e5da813b827619724a7c6ff12b22a242b2833d143a254445a87f90d96253a243c9cb090d27564b5878f0a46291c4c6c6cb135925664a889230b82244c31a83810085253e5408607146e2d0c4f5897912d2299c5fd89ab135a252657a8a471611251e22a85771815243653f82311219111e2f68446924b32145768acc8d8b370443c416b8d8a05aa3e4c3ed0f910e9e1d383af1525243653f803b189d241e22a83b31816307c07e802e9203071c65242f9855e0be2168c2d1150d23e61bf8352914708fc11446bb94fe12f435d433b82fa05e419d88a316a11cee695845687630ec439d48e78a82117c44f881089272a0c01d84929193150419784bb157d22f66608c80916327945a389e08197032c06688a3954e07f2450cc0b192629fc2d2859308e61ae2441c5251105227e1a187c891130ff465c48858bfe18fa441c4bb16c20cba43ccdd71909217e01d8ade8beb182c2fa483585ee0bfc36f48258d8e169202cca83058201623fdc635163118fe3b8863e8f971dc421747c981260e2a3cdc9e7166a27aa361c6c313721abc3cac7c30dc51e462d28cea8f1f25ec4bb85e48f071694369408f8a06023a3bfce1f1c42287c39d47798dde30143d347679b5e370239dc8f317e5144e1df85128e671b4c2f347219c261c5e6eb8c851bfd1c4e4e885888e07223c4d54701996e32e40f1837d05d51b5657b89168d9318bc0dd46bd9c1634044ff8d2b08ae2b1467e8d13109637146938ddb089231fc6d6884f1b8228e235dca8f14fd1a8e7098b66811f0e541c8828d011d19ce69384488c3316946758cfc81ab0e5402d80d48c2f0a441c542e585ca2a0a301c29104d917e64a88b2d14821762172c2e715560b922ecc9f30fb2161c51f89ac8b13286c5bc458590ce2c544a78ac68b0729044a440c5883e2dbc55380c484c31cd44b582608af31d8c54a411d9c02384c5d4811d1c5115463648b7c85af012c05782d6827b1e2c3c487f9027914d6355855a805700c40154527867a0f3405d83c28a1328d45188a9484971f1412544cd8dde1e9a257c33d079a20320d2c71b034a2d0a24fc76f0ee20d2a249ca83079a0b7a23cc829131911c65408a370d790ffe68487c91a150f261ff85791c161c0c3e543b7906a20921dac33d079a22c2158c6c50d45))) (q (q (ReplayFast.packedGroup 6 0x17ec02a402b815e00aa405c80b17ed1f763b987dc84e309c45f7414b8d26052a08ec11d144d120e0be89d4890312042418112810b021454045af8b5e24a445c47e18ffe1db43f0494985ee31ac5ff491192521f6246cca3711b123be5b7845891d718d431c834a915314bc5ad489f926a2442410c3bf0a0e184c5c945859d323a142ef85848ff7169436847c98da61c042d2474786920d1c36dcb5108011b5e51b8bfa8d9309140fc88f6825304a45c14527926a2dca21fc5650a4d046608c810682a32a04544805902a210fa293c1f9183105465418923018e0fb42b28607143a1b2c09485270d8a29145f182bd108624d40a845278a4e17a20a8cbdd02a11b16522884112b62e8a21fc0590252248c21f85a70c72048221fc6cb148a10fa2eec34b0c72245a293c8c5118e2d12254ca450c2a200c3658a8c8807100c247446d977a3202235cdd9190901662358a8100b21db43f387ff18b911ae37d805888931a4c3c4408b8aca022a1e4ca7f046205e462843ab9b5a1b12132c6fb04c90e363828d1280b30164544433b88aa2a2c605426d927a293a0b5c80302d504b609682dc824b30d40928c3284b3172c39f40cb88da1e9c61a8c33023e37346e78691091102261fa889e80b3016404480cb08c2159419e84e4819702240fc805908d611842a08a8114fe091445484e911ee030c30384bf02f227643a3408984b2159419e805908d211842a08a7f1506022405d83b50f920b0c164833b0801022654182590aca0cf402c846908d611842a08a8114fe181c1f680c70f921e341c5833b04da248c04c851d0a32032c30483590ee607fc07b8a6705522f2455382230aea1fe41ba8bb50112169c4958903052a24145a740cb8aca0cf42a0851903fe08040658aa711c615d212cc8a900b211a42308a1d146a096453f85770d9602c41188a5514b22a042a0841b075629fc52a8a590a822a0451b85ff0ee2229c1bc85770d9608c44918a2b1792245c04c83f907160e3457783410bd22d442ee85bd0b96093c4a4873e87570efc5c18b3f06ea17444f78bad049e08943b981ff097614743c68359150228dc303892314ca293212cca3514aa296466f8d1f19ea2a0438286c9183e0ecc5de8c8119d22cf46938449144a36e46d28dad1b8222a402c8c0b143632144918a810c0e3b6471a84690a8229fc50e8a37083628ac48b83f9126209640b983ab02e6248c54086070ee22f2404c838b15de0d0415485270ff227e21d5ca8114fe06fc1df8b83167e19bc26181aa84b3227c53f8a2b08362a0451b89510c0e302c1d9870519ea347c66f8c931d72329436586c704e61b4c36d86d70dde09645408a3719260f3c05a88211906337c676882d082633d468087051a2e34ac22b847d07662ef46408ce9167a349c2248b971b8a212467e8ae718fe213c7028e0b1c2e215c3e78b8b0922248c3038771179217d45328099042e2bbc3d38df50bd20aa43d4811d0bba1ae41d58a0117320f242544259877e2e0c59f85d1078227bc5d685b1137a1ff42c387d9147e20c447588ef136223c41b98b0914ca1abc1a0877316a209620b3c1670ff529362f482a911e616fc1b98a398b961d0a4a4c75f0b7d06ae0d58acf129112a674784a8946b248c4898a2b8836094a512c8a900b211a423584610a8229fc1fa889f150609b65128341057609b2512ca810c0e15045a889d511060fec3a384e913b322d4349894893ab030c632499f923a24c448c48a98ace248c2e089130c6a169c5a7841a8a3728dc28d479793461eea3c9c9450f2e1e4c1c44835959e2d0a38aca470e291e765e08a808e2b2a2419e87348c9707840e1873e8b7b2c9428380b907f5162605e80c316d605145df45278b7a22d40ff8b6a85f320e417c89ae891b34243258d0a84bf097c39f43ab992629fc246847f07561c02249c9b7107226ba1f4c8a90c490ade54481f90aca1cd20ecc03305c506f60cd817503322ad2062cb991d41022e1f482bd0a4d016602c8a810fce1db431d86fb04c901664a8879d037a016450e8a890aca2a0c06389e712462a043038a7f011605cc12488f7040203144ea408b87da2a242b28a83018e279c491860714fe022c10081ff154e2f8c3c7408b8d96031c5448565067a1cd461d88f7188e291c1278b93107220fc1f789e90b1225142e8860b01161eea0e2ca3f14d106f6540895115121e742b280591db22a0c53f8a1d0c0e031c20d89e704a622c42618a59038a36e40de84930aee0b2416183fb080223dc5a8824f06f20adc1f741bd94fe1594063841b150228dc3038253124625440de824911ee292c3b9865d0cc2298438a81d9156a2cb415a41bd9b4a324c1e780b51042320c66f8ced105a347c2098847181611545de8c8119d21bb46958457158a371442483ed0aca2a0c06388b114b225444f389ef13e62a0430385df146e3a143828e991c1629fc75c8ca517561b2c3638c1f037a09cc5a186d10fde344c57385d90dc2349c63f8449109e36b44288dc1050a375c6428e051c2e38b423a8867158e3ac47508b15091e047471487a71c261bbc6ff86d71bea1b6c5f186d305920b0c67a83fb18310ade2e88042850b373443f8dce838b130c1f685651506031c4918951143a20d417f82f717fe2f8c0e28c6b0bd20adc14286cb0bb122865b78c3c8f3b01645448a1d0f39) (ReplayFast.packedGroup 6 0x1762336c7091502224c44888950d9625444588b83146e2cfc0de890911fa0dd42e8896b12fa14dc5b78743078226b43c98c25148e1e2433687990c0a1fe422082eb034d0fbe1c48a190c9e0fba41dc1ff0402149448043ef87de2a0444988910ba22e0a41bc6cb13a209763d9825d0f751e960588a3a8c9f0e2437e86f70219175e10080bd11ed0976109825c860f0c1c2eb876d1501026e43b809a8baf2a04371830688bf0b1c1da436182da176a183c38915120d841068a1d060e159c2b18891077e22c2183c3610ee60e24544889514fe083450e888b11222d041df8541106e14644af845f0bae279c48488fd0986193c18382f703b2239a327c7730a82146428f8a81084a109c3048541077e1dcc53f8b37170617441e0860716d61e3447b8359049e05945d68a7311e61e944bc86270c9e188241bcafb0ac614623cec8911126242c1df88b083b32a0c16081d886c32a241c4889111260efc0128a1d06c2159c458436195120e24445889114fe224c1df8025112a2874458890911fa2a041df8025143a2a0c491879d12be279c2618425084e150451b860717060dd42e8866f10220fec1e08bff0a3e16c45ee886d054225145b58b17161223dc1b081650f1225e4539479d8a820efc28e85190c122a0410081ff03ee299430383750ba2220c43683c110d216c4150894506e61e24584835914e6258c4bc89e68f37093c06388f68f1733a459e46e38ffe1bec3c24009926e290c402800887132a24017425d935a0e2412e837288ef33d4371445188ee114229bc9030b9614da0f7c0030ec207ba3c2c7e718b9042e046810a8a4f248c29347778ec21cfa3bac84312820eb23a3c70518a900be012802e8a1b02cc286473393361cfa36bcb971b89123e715848e8b5f12ec4e44575986a16b46194551948e2ecc42287b301320e4a29bc1f50e85149e31781ba89cf1b441c644dd8dea0d2c2e887ff07dd132e5658352890b274442086f488b71abc2a3444f8d960e221f8c45b09090ee63658550837b113c0de41cd9552073409e434990762d1218dcda5150621e42358dcd1b9e0c6c37742f58eaa1d5c54a42cd88ce118428c429995fa1162143c2bd0a19096e241833707f500be3998a5d005d04b654184b7025902161d986c6805f021417a8a83005e08040ff8aa7077100be53f82f5010a15dc293802f01761ccc50e805911ee096c4af824f050d096e17a8527017e0542094cdc5019b376c4b04085810a0bd40a880590a4e2a0410080cd10220dd42738128819b2a0c0ff8201154e2a042c0833d166615d42738b8c817f0cf44444085819a0bd4399805902a2149c042895f143a2a0451b8607017e296c52b87e70eda2d0c1de879b0f821f1c4f789790b5e1f6205fc425084e02fc4af8a1d14fe23dc1278249050d0216399805904b6296c52b8299150228dc30387e70eda0212143ca810c0e28dc48789051666139c1df812913ce2dfc2e887c511ba183c31383c1184e193c4bc8b42810b2984042878b0f82139c1a582cd176a13b441b8829117224a43ce809b15ad096e29382f5019a1ccc02c8a7f018e23dc124824f143a243c48288fb14aa29642738a81146e2ccc3038129077e096c3bb8b7f0ba20f040ca81990f8a2374307874106de289436b82ef066a1a3c143864f0a322a543108a4912e21e121a3c3ab1bfd033617a83f102a2138454182bd099613743998a1d00b2149c53f890f14ba23ec06680c7125a23dc127823f150228dc5998607068e0cd41a488d914ce2d4441388b5077e1fe412d8b430d5e2c321a3c519078614dc5cf424382e6090a17ac0591246139c129812085e72a9c58d8347078500be05d8a83079a0af417282f305ea0f0c0178746810b2a043ba80849113150428c473380b2248c49a84e704a6246a371ca8119be1c1439945278936149a319c32d07320e422a8ca4510862d120f3ccb703ce32e214cc6330531149e29380588a5b222465b445d96a2141a1c2ccb705d632e2066ca8114fe28740a8895f0a5a2a0c15e8565084e1094066892311ee117426584dd00b228dc3038483047e204427888df0a1a279c1e38b9f1162299c2f4838514b225e446b85510fb1177635786e28a5b2a040a88a8314fe109445d842716d623dc11f84831022117426584dd00b216041bc8a830976147c2ee852d06b614a41ac8a268bbb181c4918a3714ce17a441388c10bb9237e51b88f7047e0de424186ff077e0884413823314ce1b5c25a88df0a3e14a41ad8a2786c22a4c03883e701d62aca45dc15100b229fc5408567143a175c51b8a83090620441bc83bf02d2209c5b986071176309a496c347125928961b984ed0c4d1c262618b3e8c6f1c3c0ed8708859b18dc0b082cc82cb05940b08b809437005c0098bbe827f07fc009813e93b3004c00a8bc282cf05840b348338022003c597447d906611f2209c41308f9211e41988468ad7104c42344778ad611da22dc56b08b5213e63f884e93ab31fc702496198fe380a221c443190502d605a8c8288af34b422b48a199863202130c96104c112be4508a8881bb0a5c06e43b98aca12ba09ec3b90279217642e8a888b0720142c1438192a60e02189c313150526165958a82845707e41154035806a29fa2f1c1610bc525560ca898482d305940b44885912622120dcc955037116063b7858080ab)) (q (ReplayFast.packedGroup 6 0x33d43828c56810f1504196828e80eb2a241fd858a80e301d40438070917312c42758176915f132426c8a9288330cbc20c8c609133297445742ab8d6227d4155423793ea08da2e2c5c50781222600f8aa890f728344f046f9849e092437c43978ee62c9214cca890532147a128c29d07ea0e5a082c6eb06d1015e2a2809704a2029c082805706a521de5238541168921963328861984a2a0a17fc53905fd05de0bb8a6283bf11540ef4593953a164c53f479395060afc61747478ff21f9c11045d987da2f8a221c443196e02d41e78c9319222b4c65c455b968e176223dc55b15010f4e15e83d288ef11dc53f438d88f60e32028c01100a11b8e23d874684cf099c53f464f942630a20a1c17f0c9d003e0078142841b0afc10640bf817e2a222c6c76d0dc502de544858d0a3101ce1a18201016e01ca330c3410cc100be50e802e84130b4c5e2413f801e04fa0ecc1d908d906ce0fc81b2803b007400c81e2803f008c00f81e281471bac324406984120e62014c0a3005201a234aca470d29098e1318a8483bf077c3c9445393ea114a131c27506c9090625882e08237090408d826290bf28344a88b308cef19dc4f248578c02223a41dc9f514fe00ec541483580ee2c5a412ca7f096204e23e7c3fb16d6267231ec63d065d0ade544833d056d1f3615182ad10d51e9e44c889e88e311c4540479d802e004425d854507151e4e6528a7f19221c9c412476f8ace11621b4c95106d10e3e4228843071d0a2e50a8b4484df09bc1454747871a19ca38fc3f9126a0e42384ce2b16c91bd64aa83728a8f1c64197804b020d081e09d854680db013c036415f82be0944103410b8222042a35ec09313b106be34986b1035d1ade39186868d671f6c4e083728d43151433f46779692278a336ca890a82204428e466188521a8232ec7f904621972327c6ff06d3283c4f3405f8bda23dc100845c80af017c02b839083131dbc1584051831201421b3ca8506d20d9a2fecce91a0627fa22ec23108b916ce00f8019011a140c1c843b9942a0ee204aca810fe202522c2c60712461982030c935108621a202ec06100ba0d9a0c0c181189915ee19582970f1913ce14e805a871b115440d8cad117a33ac279838d1501156e2b787468a572a042ff813683c7078c3938a7e8a1b0e441fc8868810712c453e407d810601f40e540af815e1c92278c59510a1139e2fe8b0a89ab1f3431343d3879a13c4286425584aa0f4a238c5ff08e1126e516874888ef2a0409b86b1146e181431282ab16c5099e54086ab0e3e099c2ad44618c0e11c2229c88f13120f742bd43f396c626220a1c14302a6286a0c3c18f030d0fbe432886103710d362d9834a85ff14f454942f78a7a0fca166c35f069a1162106c4b108a5076636787271179061e0c3832e839b337c67484e71501071e6898456837f257c4f041b9935e2cb44d54129958a04a2067c9510379032e50e802f15021db437140598132226a017c0cb1512033c02c802f0ace135445841518ee623da017c0cb019e13545408a89005e22542a084610f321824166877309c229fc02c817312a206e445889e7021a23f452a8a59098627bc3038a65037e174409e886d0f8a19dc4de402f951200ba067ca89019e158c2b380591161033e4a88a8100b206e40a88a7f0196043406784db13ce22c426189090cde2ffa067c1511db22a0402c80cf0372043444589510bbe3a1453f80cb1512251c74c8cf5004a18e45418eb913ce22c46d284c3121638d40e640cf8196071c54080cf0c0e2a2453f8a8305ee12f40ec883b05fe05cc124820d11ee1fe40648948838f054401280cb00b229fc0b98a810c0e22c451b81b912a206f447e8a5514b204344f389ef12fa2d0c3ee8a650f121f144a289bd0b8a19dc43640cf94fe032c0b98231038e06fc4f680cf036107365408607146e36e468f8a7f1442324c36788bd079e02d46778d0113fe1cec66f8ce90e0a002c416847d02e61af46e68dcf17be21ec4a281cd037e19bc3ee88348713376c427431b8bce1c145404151804a054202cc059112622441df4307928a09ce3028788841b120c41d88b4839b29940e64059804a0164065815109c224d4421873710d104e642f8a7e823b2d04502810c81970e241f780cb041a22441df8a890ace126c50c88b081970fbc065876d1501032e540830707120fbc1068891077e1dbc0868a7f0ee6009475c88951116382c0658a190d960bfc17b85d10e7a093c47b80c90cde1c2417140cb95021c1467a8c93079e02d466f8ced1a02345c005882f1a3e1cec23e83751db22a2450c86cb194a32b453f8db91756174460f873d0766093c3cd86c711ee175c71a88a1016233a46058273167a11dc3398a831b4a36bc5cb86d90dde1adc6e3831b109227544278e1710ae1f3c5c584910d6616145b2873516de31cc08e813908b21e9c065852b03ce2d7a1f7c3ef0ffe0e2444988910dea1e1454043ef95120fbc2b3864f0ac6286445843ef804a0e2450c83ef1c6a1e721f7c3ef14fe2a2412785d71502347c012838911262244541864f060e286433688b11706242438485d115b62ffa336ccdf19260f3c6528cad1006307c1d986c7114233a440287fd15021c1467a80b519da340468b800b105e1cec23e8eb91db2222c3658e991b7219b474285df12a22cfc6d286bd050a) (ReplayFast.packedGroup 6 0x14b41c38a470a8a2f921c3c01f003a140c584878d04da2b9414685b303c50d260ec845518161964544864d12720d242b3891486931fe41a487e715010d2654481d908aa302c18c84a915010c8e652872714690bde2fe873a85e7147c57f853085c718245ad41df83be1b4a16fc4e305ed0a9e3f187eb15290a8600b80111512109425f41fb80b607ea149c19b032a0baa10dc841167107364218a1517b9060e119855909821e02087c32d065e0fec41a40ff9092212c6258dc481bf15046014027804e307c1d9846d04121ffc06f40fd99be17f206aca4506921efa013ca810ee6009c0fc8a7f01aa1dcc31687e704c90356104846d128e019c401889d19260f3c53f846d128e329465688bd070a0a8406740a5865e12ec30b4067942a2eaa02dc3f5012e0a443ce402f88aa1b1a013c0fd14fe05f401380fd14fe0fec10d820908da0ecc60f80010dfe284c2e981730a9218a449e85d3100600ba023c5d3100624f4017c8b30c85009e07e8067004e324c1e78a7f03f208045a8817d043605cc5408209194a11b437f8cad0766115445e8c1f1816269c023802f096a027c502402f943a007c00e8293005e000449c8b330c2a03fc2e68b82805f15041fa8c0100b62a140f180a5005d011e1d98c1f1006007c00e80470d9a1d5a023c4bb0766307c149804701a903fe40185490cfa194432040d58a820fd406a846e81fb2a0407f8ad908aa302c1d98c1f14fe043c0c187e701f9060e07f84551816043c1d98c1f14fe03f4316877304c903f605981ff040208c4283810101fa2a0c1e6803b05e5043e54180ff0766307c40189a7127a11542e988b30b1a082464983cf14fe251c6528cad117a0e1460580b10462141c07d8101040207fc060802b07f6232419b8121150903fe23682090ffe037e37d87730f0a2a02050ca25150901ae088808d021d009e05080c3014229fc541848301420e1c0138a7f150600cc22b806b0a1e145c4af8c93142a174c49e889911aa12c407f80f900960b8c65282a7039a29fc541803309620b7c0c187731816037c4c28b0315022a1434987e70c0e146a0e6c45508da1b1c0e685a5003e11cc380832317ce029a22bc011001a29fc1048b51164211b407e845708a9009e1c380a100220034287851712be29fc0138a83058223543ba889904da08244d4884508da0e2c22a80fb08af1174605439583aa1d221c3cc1f076611b4104858d150102864af8387150214544af8c93079e29fc3b983b308aa307c6058395014210a41fd40a192be02821cac209151607e41008ca5102232b440188bd113a1b2c507847314022ad21c3c46d07f6082421480a085431ce43978ca5197228d2104cd1f0f1619ca060c26d14260a845ac406b80d61e2c3398d1f0b1a2a02052c0a501820e520f6c11f024a23e435c40a194ba26ba035c457041201ac2c68a8080d711b41d98c1f0cf20284035845518161c6440186cb0a1e145c28a8c93079e29fc3b98a8b0d92017c0238ca511361ecc11f80fb049a2a041c88cad0f821f1c52088bd196e32e400e801f03da1d8c557838712662a52104c0a100d611b422a8c0b0766307c22b850f0a2e145453f8a4312be292423684550766307c050806b18161c6422b850f0a2e29fc5268209075a1dd4422838b01f228b2526c0a107f5292652e89ae9487017c1fd804701f60e2c42283ad09062a0a51accad117928b653f88d51505115e05089a90b1a2a02147c78b08ad07365408cdf039a07e414749a98a2a01ac53f8d1f0ce61e2c23683b308aa307c605810100bd139e491863509cd269e1d9862f183d261654182cb1309090e0fc824292a7254c40f475383da1d4c53f47ab8e821eac3a1494993522d244d347d59512150420885228fa30afc4a4426b8d5e09ac3ea87d10fb22622090c923024128ae50988b0944f340468b4a2595121504196851c912f225c1df4a2195120cb43364a098d7e2f521efca470ed505860b0810d07bd1dae4a88a0f13591d5e5098b888c371b0450487570e9108ee3b5823a83a329fc0e880390c35286e01c806e8ccf248c303866694332a2405f89e30a822a1428c89230662245a503ca0f17f928160658a8493ff223c0dc43138626023a4f6c91f122d163e2c78a8893cb2a2428c86cb10ed278e5448541016d276654484e515e602da4e8c291103911663048458907720ec26189d1150521ce26184b113cd075e0eb88728f7f0dcc4a2860f0f7d274657589c88a872a242a180b69393130c41d82de9317281c4f789e6930f262c59389868e531ac4394481394fe12f44098a7e93832a142818366935f1bec50789e0902701944098503007206c2454c8a9151125262558a7a928312ac53149378956136c253492d8956009425346e598262a0a318c6070c6109fe542852f04fd0ac637282b092531c142f3491b96de0cbc25d88dd84ee180a2c7c5410b1d23560c182cb11c5084e3dd82130f651e564a88b4a808f1dcc0fc80468d571aac3ca4765849e09244f447118c1e237446a4363816a110c1e7881b194a251c6484051817200c4028423b8eca08ec0f1415d87d60d8a0aac15d02aa1c4417b49018dd6283c4f348e7941a279a240c48115911e2e0fc8a8119be1e2a41ec34b107a2ce246fca0d09250fce53f86b113ea0aac22683f291b3093c3ff82229177291c3658a8c851f))))) (q (q (q (ReplayFast.packedGroup 6 0x106c1a540ad940627bc25440798bd610ac05680790b5d04fe25b850080c7018c09f4791947e20c23c5c86103611e1e3fd86508f0b11ac6ff464d995a1932338c9450ce1114e4a884528ce319c41b9478190f218523abc2c310391b765d286dc86cf36b41b346178f221fea0e4c1c30ead07060e481c10e390f1e01d886486ef1504208879886cf178c30b410382060d9a163c2c7078e20321b8c7b10f5a2d12081c37106ee040a3baca890a8210843cc47578382199239cc4eb094d0db654282810a5e0db2399c5fb07790d9654282810a5e0d92120c24115051cbe4af86ff09462782381c47b0bce369454184cd1112111219ac4210e050a1e19a83c7050d1c6e41f81d680c3283403047198a7214a428e47078a9233842fe45c59b5a1712321c5d50c851bc620b879e8143182451b80a08ca7159432946ef91ea1efa373c20115591b6601787830bce36e4266834908891b4e6d786d882ab13ac0aa46d1912a1462367ca5914162ee2363c0b113f51a9e23d8783023e14b2112c22915a20892279c54109e519e66068a82864711541918c928ce70a742a583f5181118a66528628847708ec3c14617819a185c6258dc08cdb0144197466b8ff21f9411042b79512151415b466383f230da32fc563082e129a32cc1f91511195e28b858e8cab2a1408685e888ab115445e88a115aa00ba329c0c70492087a328ca810e0a301a29fc6090a3d14ee29d853f061d099e13387db08f30dcc44784788c9b22f454c83b28c931e0c54c847a875320940408b028747203c1d183a903a5190e029873c8c83150414e80888c63150455d462d87f224d406f443b80a610ea04dc09b1289112e31a844a8c572a043038a3701290ece1d988bd11422b5404246298b3a32b4450832319260212132c82304c9027e0088283013e1794304866c8c2f37744b046159bba2752306cddd109d03fe5cb80fe8bc72e5c6e345cf958a03fa2e2cac51b8d169668a86728887110c6764593888633ba005c443001502d605a8cec8ac302d46774543816a002a27cc5930da111ee2c986d288db164c675445588aa1b3a230c45510350ece1d986ce811b2ae404640478c5e011a0fec01503f90ac624f82b082ab103c4a041498292055222fc52512350e361c6847a8827118454043d5907213e20f3c62f03cd0b0615d88dc80a30b0402843638a8a22ea016c0c30596064c01642f385e62a220c1c3d50305003e0c2800e868705bc1a1433b8ac2117a132c82d04c901ce118807285ef0cec68f854319de104c39d8cdf0bf9099617b8412800b2a042d2856b1a3e211c1b18c93079e02d43b68cdf19da17f423683b3183e001431682648b4b0d8c64983cf016a002c4168cdf19d90d8e2d28a810b1a0d8c54445a58016337c676882d0ad6347c5408a5d0c761f9437387e08b3b0ecc40d456f8b9e178a0bbc42102ed152667a8705144d01ee088807b01c1150e0058cef10590cae19589d085730ea415c41fd902207f218dc56f063510ce50a8ba108660dca26ec11f024a1bc435c44cb8a062c2220cca1509b905ee0bd841884f729fc13d84b1099500f601e803b0e3514c651b895283b3076454444d389a62a220ebc1d710d104de5408605026d146e49288788a2f2d745444515819218ec10f42b186961a9c158428b8d960a2a235c87908d6312c37744e387ea0292131cbed04c5135649789ec8983254432444a993661e1a19dc0b508860f3c40d8ca506763242170c7d305c111be15f818b126d115e2d885c487b3264c39943d38cbe198a1d2c6830fde18c21c3cba116522a8a1a4cc351866047c3488c048687066c3eb43319c3e23a4710430395021fc433542d187b20f1c62c41d98842150a08dc4ad1435017602e811a81672a141818024800b001464987f11501017e3658748800b076422a8c0b0ca6193432b800501662a241988a7f15021f9c4a3856500be29fc2b2845518160b441a181ff07a62a0a1a1c7e708aa302c168856501662a941e98a8280bf0d0c53f856508aa302c0ff820100be174c40189470002284c0b5862b0696184449e867c80bf0cbc02f8907154e2a0a1a1c7470dfe284c02343318fe22a02181c2830bc9079e40181e6800b0014544407382fe1672002c1d9079e001445e8cad194a1154605807314fe15dc3f38a80854f200c459416187f6158c356408d87261e3404c8a470f6501ce3f88a80800b0e1c1a481d908aa302c326865900e60cc41a08343122e24fc4998303126619e449f84551816195432b81610e4e29fc65c8cb70ec6280413c8a850ca60084002808d0a5a0a9c5428a810c1a251438342a798a603ec079845d0fd60a9c39184d486071c9c53f8cb9196e1d8c13c8a850cb2195438082a906062a545188a8080e71154605864d0e4e29fc03980210a5a200c0f3c5d3127a22ca046c845051a09b2039c4551816195c0b0872714fe079c65c8cb70ea6078c380808d01820fd4583838b05222a043f380b100e62d4422e824d074a1564200802b150505863938a7f150a291c2a08a0f08ae0084380844f12b6257432081610ee22a0222bc545148e1c9c53f852d17ca2a021c3c34903b2115460583cf0ff20cb454087f10fce29fc4a380b1194a32b445e8cb71972007400f81e70ea6140c54183d70076060c1c38455181603b408b80ef05fe0e421c3c0e100f6) (q (ReplayFast.packedGroup 6 0x360068a888303110c2a4415d8e0a08ea028c4290856014202fca0d0ba60efc401805e813f222c04f41318792117a006c51b001a15dc53f41139872041675c87fa80f320fc24f40518bda1002007ca5502b9003603c800f001a2a0c04580511122149a04fca4502610146007800d150601e4028888502c6191203cc00f127a2564007800d110a15bc5b8403d93ea0412006c03d12be146c5068079013e00341248b24801b2a0c01e81ff0402044c25084290bd617b4018800c822727d401e895f0c9d027e2b3856310bd00f64fa89510a3600f40fc8997120100f601e856312a227d4480403d8a36254401e8a0f00f20924592403d950a00f40ff8201013e2a0a051c809127e1b3a03cc18b030100f601e85670ac6217a01eca830162028c10e89f50d622544007893d141a2a14196877303fe08040c2820103fe27d44a8800f127a2a14506832d148e1504282840502261504523820103fe1dcc4fa86b112a2003c49e8a0d14aa2964345822f031613ac4ef80790a0a08040ff8773150a0cb4007889d10021fe41de803d07d6098c1fd804b163501e615a85c90e3601e427e861103ea1ee411b88008227217c08984eb046a0be4422881d05ae0fea0c2c51d0c121e544c4828313720614196851d0c12003c49e8a0d14aa29643458302830b217c08984eb04ce223c34481d70e3601e457181f503ba266c30881850e3a18fc3be89950f6d028e28d899d141a254405142678f8a22744e18800846b1dcc542832d001e1f1444e88010ff20ef41f5826307f6012c419422f92a22834051421d950a148c523800f01822834007821d17ca003a10ec8030d961bac2e9849a841713e460341c18cd611da0c6caa707c1061628d8ad904161fd436341199d72205203cc163089a01e208bceb10d69045629788ee8227062c0c6867681b7255c40f407994e20d32035c3cd154e0f0a007ca830a3602c412480790aee29fc08c8563030a141c3fc81c10a3615dc06d8249016229fc21d809300a204642b181850a0e2b7406b80d90ab2157408a806b022e117c00784ad022609f414682dd096612e424082b883831ac451b89f512a204dc295853107e5061650789510301046628d80db00a202c4124843b012601e42bb8a7f030a117c33680010d6228dc4fa8951141e260c14186610302279c28387df0ff204620c2c18503fe2c920aec9210fe62dd208cca7f0a56113413340db8a36092405880db0ac615942b380790aee29fc10e85070ff228340b18b3112b60574449810d089a070447f811882bb146c2bb8a7f00f2036c2b385630aca2834598895b02b9087628d857714fe1fc428d857701b6063453f85670aca058c12480b100f2087408681c111fe046210ec51b0aee036c2b18a7f0ace15945068b3112b6057403c41198b6a0f0433385d50231070631c80f082bb059c2e08b7081b72a0c28d80b1049205742838b25040207fc0e0834101b6151a0e0c1c10a3609240ae8b2503fe0b5c3e78001040228343b980b10a0e08d43fc822f00f215dc53f830b05ae17ac27584ab103609dc63984c909b218f436f88af043a211418f8bf8861728dc4a8813708e20fca133ca7f0d6228dc4a889f504cd070628d857714fe01e4058824902ba141c3fc8b250ee628342608471083611320aec51b0aee29fc0c5818d141a1302098c843126a1c42057c7c30a6901e640c851b01622a1412484fb0ac62674100818b0a0e02bc03c411781620f9c08b8590815f0b3c02984db046a158c0c5824901622b7416f83f501ae02bc58d85eb0522129c207830b0262087203cc8190a3602c4542824909f6158c4ce820103161dcc28387f90aee29fc358832d15060b5c1eb84eb104601e41fd89f5141a207413a884514fe1ac44a880cf01ba05740e0886f03ba1f320aec9450d660ef4304815c90470b5c21183fa90370b5c5f4481992a2146c2bb8a7f13ea193a40bc49f0f112036709816d0e2d1fee3928eb107e220540c347e19d1a1f823f5cda50b9d11fe714847e8fcb2e6443847e3962a21c23f0cb151d451f4e70c8e2e8fa3385c42a47579c2e38ba005c00b105d150e2a1882c8e4b3b6440b43bb9db220620c3ced907750036008800d030e012c392409f8a4a1f4a00ac015013d1436583850c866b257c19a421b84360d2a031c063151116be00685ae8e3318e456d440f865a1c621bbc377151107f61a081fc829b103c3e84149829a0522199c3330ead112e449844a89f311b427c432b85760caa028c00d00a111b622a846c85f3075c17c83728fb7184c5b842d384ea20ea0c7c59510a502be029818f05a602ba3e6c1f50e390a6e43587cd05351f5e5418281130901e6214842b05ae043c1fd8a85146e01e23e9c32b0cd91ece02588d484cf264413347b187321ec2035c3f500a601aa3d8c3d106d91eb6049843a8f233694511423b8476179a37dc9bd0f2109561fb82548afb2a24196857c891b12342f343e9946e0f7444783e8887b10f421a8798889f283c227433f867e0cc437d4697986a1a5c619479f911e0ad435785f90c49055e21381568eff30d461981250d2e1dfa37dc2f5170d146e52e87e70c76146a286c38f0a19146e37d87e0868736bc6e0851a8337342c1a18d088043008c010867882db05b40b78216803706640cd82168033006400d86788f3b36941b344a9910a) (ReplayFast.packedGroup 6 0x22141df862f10061b2c50786070e7a1d240ea81730c8e1a1434185f30182089c4f385a706ea1162113c0a314fe181c16d85090356218438c8309093e26f409e41af946e254453f88030d96283c30382270e7a1d241b983e903aa05cc26f84c303560e040d74677950a181c4a883e912222a1451b895106e60fa441487d911ca188a323c9230b0a0f4c3fc878a88b329fc54184bd12be169c160871907f611640d545f98f1e0da2149c19502de29fc5078a850c0e254451b80ab0d860fa41df8b830526130c2e68719173a171e0b981aa80ab2a14317805483131a940c445b9835a0e06430865c80bf174c31788030d96283c535822705aa305a02ac5d300aa29fc40186cb141e181c4a88a370b020e041df805f06962eb44738adb03aa19da28bc9510c8e0e041df43a592a20c945a641bb950a06ec2b385650c5e248c62c42278d02171c1e981db0e9106ee01e81bb14fe2a1421f85b882273a142ef8112837700f431786b5150a248c0fc8545044e1cd428b81ba844f1b04542892314fe18bc34481f9141e181c4a882450d92175c02d83a50d962d4411387f90b0a04ec455868507d217e459146c1950a1ad44918a7f0c5e151413681bb108a145c364809701ea0e2a35ac43f14fd0f36449890b169d0eae6058461192611542b0854308da1cec3338db914fe37d457c83ab079a2e2c2ca849102250eae6498c0b08c211542b0846d0e7636e457c8a7f1bea0f3454283ab15051ace36089b08d1318bc01e8a7f03f20a8449e8a1903f2109c611467782e6130c0d546718dfe1d1a203ca7f13ea1bac203466d9b4a11aa25ccda50971041624881048aff28cc2bf44158fe21ac420a42d799ea0b5a324cead0c910e3638b8ca50719044e4338112820b221c082464f818a221c30a8451030e177c08c43479b4a0d1a326c32d0ee910561558670871b0e3418d8daf08291676314859d0c99192675986b487773ac41dd459f9d62167a08cceb10231178e6d785e28c2b3ae439245958b2a1f421c4c38910a11836306885088db11b4376446b88d6185225cc46b1c0111be43c8e00878b1db425c427d8b4e11ba0c6c3c50319014657f8050822b0454544403784fa00da0a4c55d029115fe52a857e8c77158c327455f8abe2a02091c123150114d631d8534881f1ffc3cd42878aca0a1a057c0af1501077e32481de80132964004400f93ee003a0fec40f1511004600881fc8ccf11f43f545af8e7609943f54149849a05221abc0c70cc100265088008853310842a0832d0846134a128c32d13c60a6421388110b5e0d5c12845918c82096c24183fe89bb1e0c00f8a0109ba16422b4c569122d198655385d88aff249c4f9857e8b871cb42e1462d845a228a2e1c5410c5a037c28183f5161221a22d8c5670ac615943d3889f112e28aa192ca85146e0c9200ac20103fe00521e0c5b10b860f0200ac32f002a220a327c421010502ae5428a37112202aa322ca13077e22c2321c6410906117a08fccdf1816324c22a8ce914fe047c540463f87f60dd40214639854212b2193ca8512461a1c1938ae88a2b145445a87f908b50e9e25b83a688b7248c54086071686161409d845a8be3190424188828b930e143c14577818e0324090403f94fe2a144fa8a37007d10c63f88576807f2a143038431007e13ba2e0cda506cd16d6556814c8adf23ac2d6452d94fe1fc42b743ab93421d5c70f8e21143e384c4798c050a5a37fc37183aa8b5b16d44684083857e020a2d2c0c30f6516466498c0b08f60c3460f80c106e515de3a785b70e5115be3798a96808333d438280408ad3026438f430d98160c322afc601156d134667a8c0b08f630d461986970d7215642d68a3f089d11a622486e488cf119c268839888cf11a4233878c861b079c18645598d962904402825c8aaf0cfc37087fd0e89153e1b3854d9c1616644d0408d849e08fc1cc808c8a97257c4ff422f824a1ae4348837f047a27fc281822e82bf025c2a5815e8a8f181c2a7411f9816047a1e6c46108aa158423686ed0e760d9c06683cd0dc5082e43081aa823f082c08f87868a6b03245e9453184921452295c6cb142a1d22293c88f164626ac52388d28a0b283c41b4247848e2c12128c541012609421ffc81113c5082e3c3872707fe324c10544fd8dfa0da226dc60f0f8a2d521a6c21f049e0d3225cca450d961ffc3df44b399be17f2256cb6b049223da201ce0b0b32100a08fcc351866047c348852c85e70bcc1ab8b06893717ec2af448199722804395825c864f0c9c542423d937208f2238cb6b0aad11be1db834a876717cc4e2898d0be50c3660f847a8573158c186419b876633a46058cfd180e16940cd82b8888b092405e87ac861b105c23742e7816a150a13eca8309560afc13e830d05cd10ee1f385e6850f031c1434405849e190a1f9c3bf17390f9e6528c0b14fe324c017830287c300843e443038f0629e418143cd8042006c3804343868637fa1deca130dd60e1a1a6ca150d961532191c6cb0bc216820eec1dd0be10c2e60f8c0b13421d5c7098dff06861dfc18d430398160c0c3c142c7865215a4163430388e611ec35381990d710be64fa855485af369422242b98d7211ea133c047183d098e5b38709143e1de43d4423b8d9628542e988030a9908d62e58776845f291c584421d88c20c8a0c2c6e90561))) (q (ReplayFast.packedGroup 6 0x324c22a85610a86307c5078df51a3e005444a8893079a0efc4588e351316295452c8da50ad6074c3b981fb03fe080407e828f04120fec532845f0b9e0d9c66f8e850b2a21640ee8a830a4a0fd45428a370c0e150400888c916260a0c04c8687179a23b4474820f08b5077674c84d10226179c5c586d30e421d5a0e9ca0f01562a1400a8893077e369445888fd14b225445418a7f10e60da41e68e350b02043454488951c1623ac3658a37015a120c30385d10cde1be447b85d704663a64067826103a629fc02d86a116a221140d583710265074e67a8e851816118464984550ac2150c68f856b0156160447586cb14fe015460f8a0f1bea2a1466f85fd0e76173c0cd836703a506ee4d9820e835f1cd40c4c96b07bd00565428a89015a248c30385e9015616044758189122e0acc51b82a914ce254453f8a830906244c07b8a55172a0fbc00a81dd040623da0c4ca89067a2a0c05682bd150a181c51b8923055220ac2f480ab0b0223ac365895114fe120c50780f7031200541fd845b0522180c3f7850f0e9a1e3404c88e90f96156c1df8b3e831b2a1451b86071882235c4458951141e15fc09d8b950d660dba069c167169d02b65448a8501a602b42b38167031904d60ea8195037504862e58219125502b66058461192611542b08543026a1c1c68f873b0cce33d406980f7150a248c5448055183e283c3038df512a228dc055858111d6048470582150ee60824532879d0b2a02b4449810d0c8a0efc2e8845714aa23f44f3898b10da06bc04d8bb506e61e243f789790d6d02b666f8a85146e2994055858111d6048470585df01ee1c144918e350c0e37d45418c0b1226245c53382a914aa24c46d286b908f6179c09e8e130eae07545c584910fca18541f8818702321f84742897f0f12079405689bc842b034c4a88a0f01562a1410a8893077e279c3658a89112a16044758121021a0dd432288fd14fe01542e886f90bae08cc1308e851d3223dc3038923146e06bc7058c0b08c2324c22a85610a8604d43838d1f0e76199c67a80f71c6a307c6fa8cdf03361e740e940ad8ebe220405641d38b2a21640898b8b1342388419881d284672a244088a18842b2a1406980ab0b0223ac51b892314fe181c2f4891714ce0aa40ee88f70407181c491858111d607a44a28a3712a2116c3a386ff02861be44bc85d1102d077607b89310d96283c0e9cac1017a28dc4a8851508b6050c5a887ef0542156a09ac055150a29fc54486c90aee025c2a28e0b018609142eb81f901a603dc3658e35183e283c3038d1f1506177c4a88a37015616040bc889511260d1408687350a3e19141df88110ba21c646d28e8511fa21cc74c850d14da04d4422838b07ca0fdc0738c330756329412181730466074c0d54179950a28dc3648577012e030c12281f90a6a248c30385e9122e0aa41fc8931146e25442eb851508b605e40a187ef1192156a0c6c95101562d32069ca8501a60596449889112160efc51540d3950a248c069413d9b720d0a069ca8501a628da07bc93b0b05034e5448a7f087e159407b8a850c0e1da436580d3118e018454685cb081e13bc3b9839c81ef25445448a8307da0cf453f843f018e15945428607031207fc1008aa7031a0f0c1e580f714aa2964482890f03ba1dcc542860705521da454186cb141e093c11f824d0492085412581650406026409e8a470a820bfc5d98551135a095c12e83830b7e172c1ec413d827a0e9c1c842038ee6283c101844b06e6172c38d851283bb097c48181f103b9097e3b98a850c0e0aa42f28a7f128a2ed43c487f90a0e050c4bc40f7951206243b98a850c0e0aa42f280c70aca21ec37f825f1b722a246058c9308aa06241048a83150a181c2f28055141e27ac6d28a23098621ec37f86f707da0cf40638565040207fc55383c30796382c6fa84610ac2150c53f843f0e0e347c39d86670f3a165466f818d0ee60aa43b487050d9633d460f824f049a09241258ca507ce0e142f3830b0db21e143d787a9091e1244131887b0dfe1dcc541809901ee112c4718baf1699098e09e8a470a822ecc74c825d052a044c325823511d6191a12fc2230ff22ed44fc8c6f052a2d320f4c7650ce204ea09ec39107160ebc422825f128a0ec40f4813c84bf172c12f892a83132a143038a89067a29fc21f86cb018e1594507840f11ee09241318a5514b2243c0c48771064a13d424f4189950a181c15487690d96031c12581890dfe1d1c4e5418984920fb43658a0f0eca10e41b98269116e27f45238715013206241c84263950a181c154887b0dfe1d1c4fc83a4844f0efc40186cb14fe283c30383e91706130c2e68b9d15b604cc2e3405580aa2a220eacdf5150a2d9c1b081bb9b72098a0d7c8390535062647888e9018104ce1ca873c81830bd413585dc80ab283c54286cb00aa1bac3f881630c5e248c44280a3001e16142a385ad0b4e04341a589e7076e1c3c2f983b30d55015654280550ace1594317892318b1015602a81bb10062a140608133052622441df81af0b9a169c0c4810c835f0efc53f8a83097a028c31788030d96283c303861b0e7a1d240ea81730eaa191c34282270a12279c0d587190b4d04ce3b8813281832a1402a8895112206bc2e980c0835f221444883bf124618bc5078b831162173447e82a7035d030653f8a83097a) (q (ReplayFast.packedGroup 6 0x36e4008832d0072307c38281131b4a177c7428a7f0b32382c68f8a23014d04ce74c80cf070a09ac603879d0a9a11d41258403171604f471a85e7087e33d466f83e6825b179c5c5813d02b5044e3658951150605b41428217180a223c060839f147e2c2450340df92a2177c7428a0d1b7229fc01c8c1f0022166470587051a3e21ec6d28a230032029e38b8e130806091c5b3847f1c6a1ea421f84cd19ea10ea00cc32d0032085c1bf85c30d8501066498c0b005e118422a85610a86004419684b31a3e1cec33380f70b021b2c4a885df1d0a28346dc8039183e166470587051506181c491841b11d6017c52a806f019e0e141358c070dae01c4422807d148e1e341cf839b06b2369460281ed0b2e288c1c487810a9a11d466f8cf50b32382c020846f0916384c23f8403048d01f64a88a0d164616845ca893110fa240a038c1b913fe26cc4da8b9503ae0c742dd406f883623ac491832d1506150403783590a3e28940ff8201084a118c31f83570f96224c04c86d480df150420d88eb12460cb4541878d0af6118c4f184d303fe08041ba863f06ae04342b487ca80bf160420d88eb146e248c30386cb12a228340088a8310f6034c32286ff018e17641bc87710cc2299416481ff07fe087c0f48ab4807300e401e405381f2113201cc011150629fc029805f14be2a24196806f0492175c01c8483002a045201cc05f0022014c53f806f0faa295401c406f9512297c2978597065a2a0c29987d5097a0a043178a0f0d96200c0e583f50906254400a81150e6a02f458b809300e2175c523853d0a720d8c62283eb047e2f9422789ad061e19a433a88450e26121c39f8bb107261bfc175850106a21d1c432812c80bf014c02f8a83002229fc544817302360cb44a880a30c5e0b4445f8beb051e154c1b6836513e625dc4be891f10260fac4de82ec80bf29fc4a88011117e21ec06f8bea80a7055c52f8a891926044c5418a7f002216440b5824905be05cc50680cf09060fd449e832d1816118422a85610966150c68f873b08fa060c4a8862f0e0a1b2c40185d300a6079c4a8862f0c0e248c4428a370836017c11340539bee014c39886fd0d8617cc33e80990c222e0c000883f07f631144d5887500fe16cc053863313760c5440784cf027d014e2e98a7f0492337c16f805302e62a0c2c88e99050e38d41fa8a0d03060cb44a88e851816324c22a85991c16347c43981331b4a173c278885904962e2c2a68367180e08244a1807f11ee33d407985450d4201bc31982f1060a01f4280416b941a033c74c8a83151200441438e351816118422a85610966150c68f873b08fa3a142cc8e0b0e0a32940b5806703ce00bc37e838504d612a46038df701fe13c442c824b171615346d283668227055c52a8a7f02260044544832d02ae297c506893d014629543458a7f0a8207d403186390ee607e436588030f2e09b20fac93d141a29541498066822700e40e540ed89e21e7442c80458a9a044a01cc93d141a0044544832d12a2028c31786cb03ce2d6401c873101da1b0c4408ab4807328345ac826d0ba6079c40186cb127a2544051862f026614ac4c581f5156a0ad41bf8a47147e2c2453485030cfa011404c8038839724f45068a55014618bc03386cb1006174c5ac80ed05de1cfa0e2cb8b02b7384c134415794fe2a244a880a30c5e00445418a0d127a22fc43d8beb0dfe27cc06f811b122a247c0ab89bd0292033c36588030e621b0c2ad85f31859055e4a888bf10f62fac317893d13e6028c076414980a6120c1fa824903060cb42a084e10c82052419b8b13181e0e8c197815b0395046e1248565018e176432985d703fe2a9a07cc7710e6503b650685d30389037e4f9893d141a2a241968951014618bc54186cb1006079c2e9873f05361bfc1968a830a820a4c1fa848304b6190419b829d181e0cbc1c583fd02ae03b407c811b01bd0a6e0e28287122a247c2ad86830eb6149c33e41c5900625bc34587710c222f6c0e2867c8527028c136896f0d16268c3b8861117b50a3e442895110f6106c1df426b99be185a134cb67048d098e36e83d2840f153438b820684bf25445f588bf13e61bec3ec42478fc61f84123425d8aca0ca4257885d16de0fec62288450665044e5c5824a81df2164089406f87ea19fc17d831280732a0c49e85d3075a2d5c2868845073e140c577861f007203bc03742579d32025c5418a7f0a8a0cb40fc8a0d02e6092c10c8735097a30c452f8beb12d610dc4d588070a060e3a125ce850bbe1f8c61c82478c2a04640c3824387e2297c22842338e2e04f46e7801b091908664af8a8903f230c2103cb8b1c261244103421592a2106c069420796ce193a101c6d30f0907ee52f85651631077620e83410581074e54480c3017a2dbc5ad860905522d0c1238768837728dc22940438156010a0d1ca890cb227c20cbca851246181c51b85e90552094c22d411393422e2c089418d82c6248c47585ad16e103f60cb81a311690046008803c815b248c31a820709cd015652286cb0ee6093c3b286ee802b07fc100845e802302ac2c088eb0d962a1451b89511246283c3038011148a002462088d711b623144d881bb031900460558a8512a22a2400885670aca034a008ce0b0156160447587050d962a1451b895114fe2a0c02a80ad09061c2c5448c0b08c2) (ReplayFast.packedGroup 6 0x92c1238e9916ce021c3398149181e384c0f18cf50719017e7428cdf150600441438e350e1600e460f85991c161c1468f85911d32017c19685450d422c442cb82fb05e20d541a782e480bf33d418185e70bc60e2442c824b171615343368da50da5010661a8c330d221a5c5068951019e27fc15a81ed108a291c51e4019802200643ea852f141a302c64984550072307c3828d1f0d9603dc66f8041180e13e44a18c35186633d434c869b0432165c52f8beb0ab5010600880190faa28341968951019e010461a8c330d2e08ba020c011003201044a886cb0faa0cb45418565018e176416482c304ba0fec1bc871504c2015c14540419c6a347c6058461192611542b08cdf0bfa1cec1968039183e1c14232805f0a9a36e436b8c0b0f3a018c6fb85e70082077a02fc039183e324c605846512a2177c70580110b32115423085611a3e337c2fe85af1b721cec36b80df00321f5474c852f141a1c145c5849110ce18541218187023203145b38e1300be18043e280690c02337c00c8db900220cb401c8c1f0e0a347c491841b04a601046d2837d032a29fc54184bd1926302c18685e70ece12e438184cd194a00845548173101e051c2dc806480d337dc09e85e703be33d40fc82451862165c20f841d14be2dac5f5872f0a0e25f44bb82ec80bf00e460f8c9318161194506801100321f540678cdf0d9636e43828d1f070a01a42c089510836094c02f8a5f138e07ea02fc60714fe106c129892312a2337c07b86cb002200643ea852f141a36e41968c930072307c3828d1f1506302c02f859714aa33d403e80710d4e291c58485e7073e1d9c25c8c051b4a1332034cdf7027a179c18d81df194a33d412b837f042e0d1a02bc2d506d1010667a82b70346297c10a4023941a033c4a88c3518661a5c35c86990d361a443cf40199816324c01c8c1f1a3e00640ca81990d7211940208039183e324c60580190332065435c84651a3e047c00c837d0022021c0f185411a3e302c2308c9308aa158401c8c1f0332065435c846d0e76008c2b28e351d0a16647058a5f042a37dc2a18da50ad6015c278885912a22fac4f98a7f10f62b642ae80f70bbe28346dc8a8303060cb4511879d0a9a2e2c1238b671c261c5c09e823306422aa466f8199032a1ae46498c0b06360c346528cf50e6e057c04b80690a19010608f80408033008c2b28e351d0a00442cc8e0b14be08546fb8d1f0072307c6498c0b08c211542b085431b4a15ac02b84f110b21c140538c0b08c2324c22a85610a86347c0118a5f1b4a15ac2b282151bee25445f589f31c6a22fc43d80f70bbe3a145068db90072307c00885991c16021c00c884d09e221640668cdf0bf9033639d8af9019a15345c5824716ce384c38b8a2301a6254461a81ed0aea178441c8a3f140d034e232811e814f3a641258b8b0a9a01046038cdf1b72302c23084550ac22a0c2fe84f90e760d2409440418022008c2b28e351d32297c10a8df71a3e324c605846108aa158466f804080af36e4605846108aa158454187eb109a1cec1a4846c80833a142cc8e0b0bfa16bc39d80ec80473a146dc80111816118464984550ac2150c53f8039183e166470587051a3e12cc39d8667004606540cc86b908ca010474c80a70dae037c0728e0b002216646058461192611542b08543065a12cc68f873b0cce1c1401c8c1f004606640ca86b9014e36e436b80df00823a6430080f70b0225447428a0d14fe248c20d88eb00ae160420d88eb00222a0c06381650bb217dc16482c317060efc1fd85d10df223da02bce3501a6295442c824b1716153402b80630bce337c1868cf5012e15142cb8359071d03966fb879d0a9a11d41258b8b080638d409e843f0bce33d466f81de81bf36e43068da51445029e6498c0b08ca047a031cdb90ece19b202bcdb903722e5414287910f01010601c8c1f1926302c0118199032a1ae4232837d08c211542b08543002212cc68f873b0cce16042ef8e8514fe16647058705010e01bc03181e31bee329466f811f09e20c6c3ce813d0a9a384c23a8403048e2d9c23f8e350f5210fc16b40239816118464984550ac2150c008832d0966347c39d86670b023a145068a7f0072307c2cc8e0b0e0a2a0c020824902e6046c71a8cdf00c63a6406780230b0201040318e991506004453f8173023638d46058461192611542b08543065a12cc68f873b0cce03dc36589511d0a28346dc85991c16181c4918a370836017c4758a5500e201f44228a470f1a044c1ac8da50a3e2be410480a6804737dc278885904962e2c2a6879d180e009c0cd84f911ee33d4619812503da039c072802300ad029e1c48a23008b21643c0804480c729fc0b98cdf1506004408d8e351816118464984550ac2150c19684b31a3e1cec33385df1d0a36e401c8c1f0b32382c382854100de018c6fb863909e207e4104885919ea1e742a68b8b048e2d9c709813d0bce11ec1a487171b4a288a020cc0b08c2324c22a85610a8600442598d1f0e76199c7428a0d14fe00e460f85991c161c14652802f008237dc2788133002216647058c0b08c2324c22a85610a860cb42598d1f0e76199c65280411bee13c401785df1d0a00e460f87051506150466f811f0f3a153423a80df014e18240508a770b2e109c1008cf506ae0f9c71a812c814f037c52a854101ee)))) (q (q (ReplayFast.packedGroup 6 0xa0c449810d0d0e0efc22d83c10fde1fdc3ee888f0ab21c8a019c4a7085210ac28785eb16d60de4019804280df2a0c24183f50306001c0bf853d0a720afc258832b094e131c1fd88b5045a0bfc5e5839917620f4420680e301d6087a034ca810b1a01a41968011000e158c53f8a83090601bc21485eb07f62c5c04982f280df2a0c241832d0656134a034ca81150a181c49180ab14fe2a0c00380110ac6283c0bf86cb0b0223ac03484290856120c5b585eb06f22e0c31f803280d32a145408a370c0e248c53f800702fe2a0c00882bf0ac612c425380b3112a1b44272809c806722d410f865d049e06845d6402f910a03345c1401195021634008402d8ffe1f9c50a86cb06f621dc41f8839083225142fd85cb0c9601a2008ca830226001c1638e350022150429e8539148e29fc0c1817f1a3e0cb450a86cb1502158c258858112a221dc11e8845107e23ac01687730a1e08040ff873909d620741fd8b6b06ea00cc06881f7005e17ec2c080f70d96248c0868b190bea295403e402f822a3a14140869e805b2a042c080110d96285443b883f11d6291c2a08951047a2a0c0898007058e38d407b8a7f02fe347c1968563116a1fe42bf83230b161614742811480232a0c0898007058e38d4540832d12a2302c2308cdf016a08742fe82e70e0a041467a8943038e11f43f58d1f180e36e436b80a7142a3294649802f14fe0044100806f01de108420b85eb1d0a00b408a816f032a0dfc26589fe81df0414089832d14fe324c6528c0b005e33d4540870508c2337c05a821d0bfa250c0e38d1f180e2a0c173847d0fd636e436b80a7002201bc0ff82010ee6001c1638e350ac625440c1817f09621ce4077811d022a148c742411d94ca1a5411e41159d32044c540870519be302c10e810519ea250c6038461016a17f40e38df70f3a15345c58c390bbe2a0c173847d0fd636e436b80a70922219c2cc80070ac63294649802f1c1613742f3813d1c262d9c50b8ead022e167c0c383f081df001c0bf8a83084603bc5b580d080df07fc1008a7f000e05fc2b18a830962106c08a851d0e720d7c0654011950216042ef8a83000e0b1c71a8563065a03dc68f8599142a1c1466f8e0b0de23a1442c811d1502001c0bf88b50ff215fc19689510836147c037825306b216145848010823b37dc3ce854d17161f8c2c78e990082033c61c83bb07e2061c08b8ead142e2d9c709813d0bce0c342e4411395021634082811d022504962a08a4715022a143038923015628dc43b8b4310721aa4475845b0c46258c4b885a0823f1b4405941138a82291c07b8a7f000e05fc5408a850c0e248c3658563150612c42c080ab12a228dc089876b047a237c12982010a1e07fc4da89b30e72032c059828311260434343863f077e116c13b83c10fde1fdc3918676823b29fc003817f15022a143038923020a158c54184b1015628dc089820103fe045439c81198166225404e4115950228dc3038773114e07fc100858111d6254453f800702fe248c50a86cb0ac62a0c2588429084217ac5b5863f019e00cc44985f513f206ac55a87f911b208d204eca81150a28dc3038773114e02ac2c088eb1246001c06580b30506224c086863f077e02741e083270f19044e54080ab0b0223ac5428a3712a203dc53f800702fe181c4918a150d96158c54184b1116a1fe432e8585168604ec2bf819710c2178456786af0cae043408e876b156a17443d58a3f0d1a1a3c2bc4105800e2a042b18a7f0b1a07e412286c90bae030c2f589d9000e2a042b182450bae1b2406185eb03f2306407b8a150d960d140bc40ef800e131423340ed8b3a164a034c0690e7d001e0038a8081cf248c445891681cb16647058a230f3a081a069c6170ca1033650783f2818b12ec0d78142812f37d409e8e130fa6025c05ecb8b018a0412009cdf5027a384c3e980970025029e705859901be1c2c1c440139716004a04bcdf50269001e2c68006811f0d9c044ce85031e03ba038c951150a28dc63484ee80d3076c3324019840202f410f40138922193a008c5e10371001e034801900121b2c5078a891666004454189510b0200e4143805714be29540098c5f0d8a233446588eb077e26cc4da85e109aa0da42c389bd041e001a034ca7f0079017e49a81cc800f25a44b287fd000e18843ad88568027120c12d833707fe09440098b6a80af254452289c7169e187410d884112ce281a01ccb330b0225443658a0f1512291403088430b62294c2e585d1167226dc447896712da25c44a2860102862d0c3ee8788803300f454480390e0a004468f801900ae301c0138cdf150629fc24183f5065a302c6498455183e13e44a18c3518661a5c0928cf50d22025c2a28c110d42023c422801f0c2e283c0178ca502e61114052814102b2152a022ce850b32382c1c4804480af29fc00c805f1506120c00a80110d9628343ea832d12a2015c52f8beb12d606e43b58845148e022442e405792a21b2c297832d022a147c0d7837900ae311202fc01900220cb453f8a8301ee017c61a8c330d2e010434c869b0d2215042c88b13111e297c1d0825e80bf25442ef8e851a3e302c2308c9308aa158466f82650bfa1cec07f8a83002200641438e3507ea1c2c1968a7f0072307c2cc8e0b0e0a119402f8a5f10f6085437f8df709e21e7442c854d1716) (q (ReplayFast.packedGroup 6 0x8b41fd81d100ca09c402e835280db001c54080110a36158c0c58a8314fe12c40118a851246181c12485a50bae01b416284eb07f605ec0a28531116a197443081b7035901b653f80070ac609242eb8a830b4a181c49184170962062c32f892d04ee0fec0bd8531116a2d6c0da865d0c12082a020c00709922a0c3d888ae8047001c0088a810a36062c2b18a8314fe169404982c507f622d4011818300d214e429e807f16be09242eb84eb0a823a642ef8e85023638d468f8c0b08c2337c05a8c9308aa09942fe873b0a8a1c1467a8943180e03fc037820d1b721b5c053885910ce16645798a471c16010403680690a8215145238007150629fc54080110a36158c037820d12a208f446f818b0b4a024c16283fb116a1fe401181830a7214f403f8b5f0a623a642ef8e85023638d468f8c0b08c2337c05a8c9308aa09942fe873b0e0a33d44a18c0701fe36e436b80a710b2219c2cc8e0b0be616146d28df706ce288c38b854d1c26100c5b38c39142e3ab408b859f030e0fc2036cc1f08f6179c03187670a9a2e2c61c809d12a2001c5418a7f0ac61fe454082e3031614c42588a0d1246181c1668547168604ec5ad88610d262b3c15a835b05ba05c40f5837d062e01b204ecdf70e2e384c5b38a171d5a045c2cf818707e1024e03485411d32177c7428a8314fe00440038a810a36062c011811b1c6a347c605846119be02d4649845504ca17f439d85450e0a33d44a18c0701fe158c037820d1b721b5c053885910ce12c450681830b322bcc29e85391c16129c020809d000e2a0c53f8a810022146c2b1806f041a008c03485450e0a347c66f8c0b1926115467a8943180e1dcc0ff8092813b027460f847b0bce018c2a68b8b1872028c6fb813d1c262d9c50b8ead022e167c0c383f08147001c1668024813b001c264818b150601fc4ce88af073203cc07a80e907a20e4c2068845063e049a011c0690a8a33d42a08a47000e2a0c53f80111502146c0c585631c162a143038a370492169403785d7141a008c16284eb07f622d43fc8b43024a1a4c36681708047347c605846119be02d4649845504ca17f439d8a810e0a250c60380ff1bea001c5418a7f0ac601bc106879d0b2a062c2588a0d04922a1451b8607124602ac2ef8e851d32254425388df047a094c011802505061a1c28a845b0ee61fdc52580c71c6a2164433809d000e2a0c2588a81127a028c2f9868b08d1027660f847b0bce04f470987d3171630e41dd83f1030e045c7568a171b4a0752034c007150629fc0088a810a36158c034820d00df001c21584290ac62a0c2d287ce80d32a040088a7f000e2a0c258851b0316158c034806f05960b141fd85310de22a144918607133a22d425685890cba051443081b7035901be0038a81002201a420b8523000e2a0c53f84b10316197c2b18417150a248c303802504ee01bc2d283fa80df2a14274806e80d3001c04e84a100d2001c2b18a83013a0b1416583fb016d0276034801114fe001c541809d0ee607e4013820103fe024c2d285ea813b001c034807d085210ac0038a7f1502004428d85630959024e5418a810022146c68f8c0b08c2337c05a8c9308aa17f439d82650fd636e436b80a719ea001c53f84b10ac605dc4a8818b141a06f474c8599065a177c74287051c16129c08e86b9023616943e78e3504ea207442c80cb108a219c6fb879d0a9a2e2c61c8093000e24f446181d70cf6067a049cc1f08f6179c09e8e1316ce285c75681170b3e061c1f8407d800e158c05b40699502004428d80070316158c5418a8500d20b2c16283fb0a62024c25086d080d3001c0088a810a362a0c53f806900fa080404e85a50bd502760088a810a3601f45428a370c0e248c0038a8314fe12c40c585630232129a049ca81150a28dc303892305521da45eb845a80fb001c0c58a8314fe12c42b18a81150a28dc303892300de10a421584ac80df2a1408f84a680d32a04008851b03f2001c2b1818b150629fc2588a851246181c51b8069085210ac2564069894e0d140594011800e158c008404d80d2181c49187f1015a126c15182ad10c2013459040698b4e1e840c6402d924622442b7810c8023004454086cb0fe200b43b9855f00d2291c2a0895100f901a654080110fe200b43b9855f0c562a14196800700d218243cc857d00dd01a654080110fe200b43b9855f0c562a143588b430bf601a2037c95f0d96001c3758a0f13ea10c4447833514121a744c34069800e1ba4452857d0d6227d44c483bd111d00b6008800700d2024c171895f085210ac2a08a4715021fc40038a1500de124c1bc86350bf603e44a28b6b155a00b40e4834c812701a44a880111502150452387f10d622d0c30086cb00fb1bac50789f508622c8a037c6e90516229441f82b080d32a04008862b150a0cb435887f10a7e2d0c30085fb000e285437488a50b1e061441f83bd13fd00ce214842b094611c2008ca810b1a29fc54180070022158c507817f00d2150429e85390a8a291c36584b110ee1dac42282a5137600cc0c183f5090601bc214842b093217ac5b585d701260344127830f1762140443184fe80672a042c08a470d961dac53f8a83000e0afc2b18a0f02fe12c454280ab1246181c475848300662a042c080ab11d62a1451b8607124626cc4a88a7f000e05fc2b180250166) (ReplayFast.packedGroup 6 0x2a8403e8477026e00644ed8637122502d651b86b113ea036c1de8a130dd6003c3b980b50e961afc59d87430bfe148205ac7730fda28a41b98829053e260415789cf139a16ec2b840af8d622a145448563001a285436580b1001e1bac1de858113ea06ec07b8951008623843128605136a26cc27b87230bd2195448485d10a161be43a1870d147611da056ca890ac62a0c0578a7f079202b40fc807301721e8a056c0af01472a0c5448a7f079212ac0bf8563001a08c454280ad016222d437b89df0dfa277405182010e72032c14187a102ce0d2a059ca13192232943c18267010902be542862a815b05fc541803b046212ac5448563016203443d288b5049a1be40ff82010baa1ce42758833163612ec13b8bc718e60f6c34f4049857e29fc258817f00762b7c544818304620f5c2b184a7098e0cac0fe84d70b7a0244187839915260ba41f18ab30256012413d40558162158c3568055147502ae5448563029a06440c984bb1512077420b85630a8205340c984d28147224c44884170956158c53f83c9046200ec0bf86ad1426236410084eb0e72032c13b83fb16360dd42ea8512813b120c0b0408f9bea0d9c5118df5150a26843ab880d0bb501f63fc81a4807f236401f4027951215041bb843d088206a2005ce990e0a33d40058d1f0ad62a2403e82210b9e009c047405386e602c4029409594fe08c403886cb012610d421b81a881271f544a88a0f146e148c4548a470ee61dac591897504e5001e3148d1f000d01fe118817f0d5a236447a4007980e0824356800680fb347c39d8cdf030101c62b38a8880df24a4235406d867e28e42ed40698216101408440678dfe2082032ca450d96183c26d8b9302a1014e3e286cb02fe08c435688d90ee608040ff87bd04260b3c04c8a4714de138a026c0b111b1010e3fe8572807f23d411040398d96284c4018067127a1a2c4b786110ee21ef2019ce0b0b321a8a011c7c50c1e136c20583968023064c0c8810e800f18a46528a7f19221c9c04286188007001c00185631511000e5448a81006601340038a83007e008c00184170a5e18ec19b814d0b6a29fc373833912a20042001c0031502008c522805f00062ccc42185a7140e25cc2c0883c806700fc003866300472a040118007007210840264023950200e4003842908562dac01181f90b1a2672011c0030072257c00384210d9610a42158b6b15022ccc0118003148a2dec50786c918d226943ff84850789008e53f8007004600ca01cc9510086000c5408b33148a2a0c00380390b02013431d8a7f0a5a27d43f886eb1706086c2cd884100a625b4503404d8b02283c00180090d96012c4a88b33148a1b143b58b7b11d62e0c1df89b30bc20f0459189450c02183c3da86270ffa15b2021c00700721b2c0fc800315022ccc5228a83057e00fc4a8804b03b202dc2c68009141e1604362876b11d62e0c1df85e10a5a0f040bf818303662c8c021853b0c02013202ec9b9141101361e382408073013400183b9150200e44fa8003126a210c50681d70142014a026c003000e10841dc403994fe000c540803880971fdc2bf40438ff21f9c45a403f95122a1454080031246010c53f87f10dd6222c01f404380962a0c003863b150a248c001888b00061b145408b33077e010c0268253078101365078a850c0e01c4001404b950a000c445804b14fe1bac54087f1150a000c491803e80972a040018038808336e436b80de804304f438b802100360572001c003151100b609e871707c2179a011c95114ba28ba00cca59127603c2008c9f5141e1dbc2aa4003800e2a04008851b0ac6062c0118003049200640168007082e062c54182b90ac607fc2758041141a1dcc0aa8281125a148c523852f065a2a04358816304921fc42af89f512a20ad42db804b000e2a0c27581f103c2070c437871d108a169431e404b84c618bc58e80c911d6196c00083eb07f6012c081402d80222a0428d80070ac6000c20b8023133a22a4003818b0ac614c454087f1150a248c303813b0b0a058c01681d280832a040b18773000e158c20b8a83141a1fc454289230c0e24b4057802d050609dc3bd83fb06ea0132001c0071502158c01180410fe201943b9855f00060174304864d141a033c203405d92a2017454040658006008c54080070022146c0c58563049200644ce80c30bd60b8c04a860112a20176155840680a7254454086b1012a0aac4c486011119000e020832d1502008c3f880070022146c2b18a830492169403785d7041a2834001877303fe0fec27588b9000220742af89f512a215fc42280dd13fe26d44d985b703ae24c449d85ab137a014c39440039502004428d806f000e158c171802300822a0c25881830492175c0c5807f012a18041f5862b116a067407e832d0d6227d44a8879513120a0c4dd888f00060174275849d02e2054c4e085030a520dac16c83d10a020bfc12a8a9280bb2a04008851b00de001c2b182e30046010454184b10306062c03f8095065a129c03e84c909b20bfc1cc83d106d501060118a810d621fc400380110316158c54289230c0e104c51b87730c4214c4585813b0472114a011c00700222a0428d8563150629fc03485390a7a2bcc011806d0b4a010416280748083001c5418a7f0b4a060c140852f082e12c40c585630cbe24b402081cf00fe))) (q (q (ReplayFast.packedGroup 6 0x3dc20d8951141e160451b82311456271c45f89eb0c8a1bfc086849f13e62bc42ff899f137a1122009ccdf00262a1400389510836006403889c7093e005200cc007001a2a0c00883c914fe2a2432180f7150a106c4a886cb1426150420884bd016228dc01d823100321dcc00a8a5500422a144a8801514aa03dc54183c9146e29fc01d82311512224c2ff8023150a28dc2ff88a71126003407b86cb142629fc54184bd04621aec0be869311b204e43c482350f8a1f043e381e508f224743ec40238976009c37f8143131617e44be891d129d00865c183bf06ea1744473898b07f612ec3a1897b052e0ddc3c68441034e1d642df85a30d0e23f430283d505d5005607b841b0b0228dc4e388bf0c8a2fac08685ff12fa27cc4cf894e8027347c0068ca5183e03b431485fd0e7609940088a7f0e0a001c544801312a202c411881f9153e091403885070dfe21ea009ccf51286004c003800d002232946498c1f010a16045428a370f0632dc65c847314021d743b1804b1246181c00a89510d96283c07b872315690056343865512f613f2009cc070bce03fc00389511d322a0c00883c91c16160453f8df5150a2a2471a801500e2271c6d2810d06ce165400981dd09060cbc1bc8516802b001c4a886cb0bbe2a0c00883c90162382c53f8a891c6a00840ee8483002a031420040219d3237d43ce85951b4a025a00cc4bf054205f422340118c562a12007c0b109061b6a004c5d708b9001e0048a89000e10a421585ed1506003c008849509461b2c1eb8429085617b420b85630dd627d401585eb07f612d42048221164a0264550824f040a2a343c98a47050614fc3ca4011813a29fa007c0091512001c214842b082e257c54184a109461254007800d01ee28543658a830d621bac4fa82f9008629540878031106626142ea82830e860bf43a882e110b5003e53f882517c2020405440099512001c5428a37085210ac2f6856315060034365800f150a2a240038429082e00242518020801f29fc118803b096205fc02884471606236456f88330ee61a4c50785d5085a1cfc3b0830705d500260068a89000e108420b805d0d962a14214842b0bda257c2b18a15077a128c05a8ab50cd604da003ca83151200240038a7f02fe08c41d484b1007602a456f4007951200242b1800703f22762003c009000e2a240078951001a1b2c5078a450ac62a0c1de83b914a6223c19b80110045003e5448563150601842ea883305320ee2004c0071512158c5418025057e002453f84b102fe129c50e8a8314fe18ec3658a450d8a05fc1188563016222d40338055007e23643b9817501a900260068025000e2a144458a831512158c058800f000e00940048a84801f0ee4041800f146e0ef43b98a290375003e00c8193032212fa004c00d077a284c00780090dd602c449a888b1506291404f884304761b2c02180ab07ea14444a4806913b624644cf87e90b52252c01b4025800e2a144458a890ac62a0c00680b1009229fc118803b096205fc356807f14760ea45588adf03fe08040488739004a04bc141804d151201242b180b114fe01cc051404d829628dc0a785a303e607bc2764049800e24d4542888b1512158c541800d013e017c11d8a150d9602c402486eb0012003c29b8061129a175404d883300a613ec08384bb02221394244804d164a089425280d901ae22b2029c1630dd61b2c522824f172610cc309827c809b29143b983fb16aa00043ed4049801a02c43658a15013e2914358805d146e106c4a8849f09be0ac41b986130bfe0e1c5c98a750dfe141a003ca83009a2a24003832b002200345418007009a01245448563065a1394195805312a2283c37586cb00560a641fd84d3164a27941718a47049e1e542828ba7052a174424f40539512158c25587d700e901360038a89150a0134542862a809b29fc0bf8563046222d40068a830ac629fc0bf82bf0962129c0378a3700762ac4349895109be08c40fc80cb0506260c4aa89d700a601344f4406f94fe07741e485ed013900864fa89510dd6158c541802b07f602c404e81c0800f2a24541807d015e2a2403e832d150600343758a130d9603dc4a880070086004417c8497094a09d440e8a550dbe211406e8587126221fc2b8400780fa00345448563065a13941de8a130dd61c9c6dc8da51a3e329466f84430a921cec57c870519ea07f45418e3504761b2c2ef805d12a2307c0588007144600840588563007612c40c180d10f4a1ab437c824d03fe08042ea873909d61a7c13a8b1a80433244059806f0a9a2e2c05b807d015a3a1471a8a831b4a001468f8a890ac60cb4272800d194a337c22185490e761fac6dc8af9014e21643f18c1f010a288c1de8cf50ee602d46fb802100661f841dd83f1030e192450b8e990142105205bc9e3016e088459282e3156a291c3fa8211172502be53f8231007612c40bf83a915be02a60bf84b1007608c41eb8563016222d403d81ff040213ac05440ad94262a242b1832d150612ac29188a90fae07fc10083fb0d9613ac40e884510ed01f6544807d14fe08ac03e80ad150a2a240068a13150629fc258803b15621a4c0bf8adf046228dc2b186cb12a202c445a84df11b21dcc0ff8201046a1ce44a280cb0f120a0c30086f480fb02b40574019946e1ac44fa80db0b021bac110866b046e) (ReplayFast.packedGroup 6 0x103c0058a850c0e0c044828a5911f6242c1f6806b06f22a1450989ef146e0c942f485e5170625e42e88b7f16861d0413c8722801f00345098005000202ec2078aa5017e146452386cb07da263c03585d106f2169c4d28079106d002e5448001004a0d5a004c001151207fc1008aa70769001e5448005000202ec364400594fe00140008a8906762a0a002ca130dd61302000c58d000e0004599801714fe002c0028a8880030034544800b002e29fc118804b000202c400483f5004a0cb4541800f0a0e004407d863080232a24541800b002e29fc00686cb0462012c00080b10012009c2ae8ad900e200940118cf507ea0f5c01d807b19260f3c0c187051a3e3294283862d01f6337c22185490e7600546038943146a32dc65c81e30ea60a345d8400f92a20f5c5a882d3028500261368a13108a011c37f8507048a03ec0808aef148e202c01c40018016005c53f8a89000e0004599800581622a0c01d82310b020f5c507895100ae01c43648013090600444f3883b04ea003c00483fb0031000654480010aba01c4005832d15060f5c058801714fe00ec118807b0306001c4a88005010e15045158beb0dfe130c56581390bde0d4c0278ae105ba1e341ae846314490016544800115b201c40058025001a329400b8c1f01da18a453f87051a3e00140118cf50a921cec00a8c0719be250a002ce991506001c006800100e23694002895115122b6400585991c16329400b8c1f01da18a41eb80b114fe00ec118807b0e0a347c71a8db914562fac01086ff098637dc2838acb048a19e467a8549109a1cec27880e5180e337c4a14015800e369454180050b9e2a2400b8a7f0906002c01281311d0a1c2c74c85991c1638d42e2838910b2092c0108b8b1bee153a000ca89002e29fc05886c919ea347c005800d194a307c076862909661cec17b80250b32382c649808515060f5c01d823100f61c140038e35141e1b2c2ef8951004e36e43f58001010e1f542a081e31d0a337c3c180d30bce010436b80630ece21642a68b8b048e00cc09e84b91bee005420d801b0b0223ac49186ff0dfa0efc4e988d9093e043421782890246245c2fb809907f20dcc57788450241006e4398da5099a19e45658b5102fa15ec1ac8a2080030034544801714fe02c43648cf5183e18a43828d1f0002301c66f89428003001c00680f7183e18a417b8d1f1512002c1968ca501da12cc39d87eb1b723a644a886cb141e005c53f80b10d922a0c1eb803b046201ec71a86d7000236e468f8a8900160cb40068ca5183e03b431484b30e761b5c705859905ee1fac0208a0f019e25442ef86cb002e29fc05886c919ea324c04282310e0a1bfc46788d900361dcc66f85e70f0632e400e801f140212043968503128a291c02c850c8003279c6d28a2300021ff446c855b02fa0a14022818910b9000600389511506005c53f800d141e21cc4f38a2b019e3a643658a8900160cb41eb89e9131e10e44a285d100562d4400082751706127c4e4889b0052182c08e837280572a24005832d1506005c53f803b04620f5c0038e35159600d433c8045012a09fa013c951004a0cb40588183007608c41eb83f5001e09d414882bb1076050c45a85070ee6093404684b706220ba2012c2010d79004e3658a4500ca004a00dc00d0d96001c5078e991506005c53f803b0462002c71a8063019e15345c58491017a092c019890d036204f421b82351bee2514049401980ee102407580e0802f001c01e400b950a28dc2c0800b002e2a1430388eb188223040734017950a222c0b48827118a168a009c951141e018452985cb111d004637f89bf077d002e0068a850016106c017400b8016254400686cb000e283c00980b10b022a1451b801114fe08c45448a83083603dc00b807115b2271c43d88bf17d61914086849f0dfe130c4f98af1133e08a409c8693137a093c122823509be1eec44d8a3f1332182c0608372802f337c68f800d194a307c0768a89002229fc11883190a921cec0038a850162005452a8cf50c520bdc07b800b12a21b2c2a080131d0a324c0428e0b146e1c146fa8a831c6a250c60380ff0032120c1fa86411022003c00b8341057602942f884f304de026414181e312aa1e0c2f3879d0b2a216400d86ff13a6088c4c389991725006e2ef8a0f1c1637d45428e3500da36944d082030389006652a80f7150a106c2ef86cb141e3a147058a370e0a37d468f8e351b721e742ca885900361bfc37e89d3077e23641ee85ff1b4a288c0168e130032127c45340199c162a1471a808f1716091c00c8b66803736e42ef86cb141e382c6fa8a851c6a262c6d28557144626845c5824716ce384c38b801b0059002e66f800a804702c4122805b08b9002e0088a85000e2a24005807115b20082005cd1f001a329460f80ed0c5217f439d8265002229fc118870515120c6467a8943180e03fc0054021801a16044a889c7021a1b2c50780b114fe08c4541841b01ee28ac45f8beb0a2e267c24f86ff098627cc2ad8229027226f43fe875d048a08d444d86c30c162ad2005ca89002229fc1188319001a1b2c0038a0f002602c47058a85146e37d471a8ca5083603dc00a8a5500421bfc37e83bf11b2127c2ff8da5114e0064005402192a21b2c5078e991c1637d45428e35131617042ab80888033176c19f8258802b)) (q (ReplayFast.packedGroup 1 0x2a0c00080bb15120014467820103fe2a9c1da40059512000419e8a83000202ec0038a13000a00243568aa5001e257c0df89e7000a000405d800d0012) (ReplayFast.packedGroup 0 0xa810006000400285651511001654480050002022c54140058b1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a008009400008080002000000000000000008000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a008009400008080002000000000000000008000000810000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a008009400008080002000000000000000008000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 87, 157, 175, 183, 202, 204, 207, 219, 229, 231, 235, 242] 0x408a008009400008080002000000000000000008000000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
