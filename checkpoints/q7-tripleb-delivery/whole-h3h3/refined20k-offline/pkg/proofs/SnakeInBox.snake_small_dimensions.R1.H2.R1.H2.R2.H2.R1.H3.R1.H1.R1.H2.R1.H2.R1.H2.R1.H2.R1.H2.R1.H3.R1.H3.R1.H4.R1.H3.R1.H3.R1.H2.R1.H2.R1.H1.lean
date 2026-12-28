import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232463889)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e4748b9)) (.fork (leaf 0x1aa25449815) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f637c6d89b)) (.fork (leaf 0xde19c2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c62cc51883) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021fc3783f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd0d9a244)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc217c2781f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432835) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11e80c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea35462895)) (.fork (leaf 0xf61bc35863) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12689c)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1b21642b849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f470881)) (.fork (leaf 0x13225c4a889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8d6a236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xda19426845)) (.fork (leaf 0x1722a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1de33c5786f)) (.fork (leaf 0x15226444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd7da8248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c71867)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x120810)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b43582d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xb215c2a849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c434831) (leaf 0x139842))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb4d62234)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3446784f)) (.fork (leaf 0xd619c32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12222408809)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d239c718c7)) (.fork (leaf 0xf21dc33857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee35c5b897)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ba344668c5)) (.fork (leaf 0xc21742a81d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x5602c)) (.fork (leaf 0x1b22844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbdd742e6)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21e434865) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb215c2a853)) (.fork (leaf 0x1762bc568ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x19623c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219431825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4c821) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x121892)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc2782f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1a233c668cb)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12e25449883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe6dc6250)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d232462889)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x10116f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c234466851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd259d338)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be344678c7)) (.fork (leaf 0xfe17c2b81f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d81f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xea1942a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f2fc)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17e2bc4f88f)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdfdb824c)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a32c6284d)) (.fork (leaf 0xc21642a849) (leaf 0x12c828))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7)) (.fork (leaf 0x1422644a889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbbd702de)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xe21a432829) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13623445883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1021e434839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xcad8e240)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0xda1942682d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1a224446889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1288a0)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b6334658c3)) (.fork (leaf 0xc21642b849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x10ea1b)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb6d66234)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c678af)) (.fork (leaf 0x18628c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4346)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1be33c6384f)) (.fork (leaf 0xe61ac32863) (leaf 0x12f82e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xee1cc2b837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10c14b) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfa1b435865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe2dbe37a)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x720d412815) (leaf 0x7506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1b43582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xda1ac32863)) (.fork (leaf 0x1762b45588b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba15429845) (leaf 0xdcdb224a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f821) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x102a03) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xced96242)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a626c49883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xe7dc8250)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a232462889)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233464851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xda1ac1682b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239c64869)) (.fork (leaf 0x2022043f879) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xbe15c2781f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc2d7e23c)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3544a855)) (.fork (leaf 0xf61ac3184b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b45582d) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdf5b724c)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a23346588d)) (.fork (leaf 0x1b21e42c857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x1722644b889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb9d6c236)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1622a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1922a444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd8daa248)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac33863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xba1540e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43b839) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21b43282d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe45c1380)) (leaf 0x19a31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b633c668cb)) (.fork (leaf 0xb215c2a819) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb5d64234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd55a3246)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de3446784f)) (.fork (leaf 0xce19431843) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x15222414809)) (.fork (leaf 0x17e27c4d81f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d239c71867)) (.fork (leaf 0xfe1dc39857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da374688cd)) (.fork (leaf 0xba1542681d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x6704e)) (.fork (leaf 0x17627c4d893) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d21a432829) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x15e2b45582b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xea1b434865) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1f61ec3983b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xcdd94242)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c678cb)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13625c49883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe75c7250)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d234464889)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021c437869) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11a804)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1bc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3345686d)) (.fork (leaf 0x20220438841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1021842e859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc4581300)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de33c5788f)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1da3346584d)) (.fork (leaf 0xf21642a849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x4e01c)) (.fork (leaf 0x1b22644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbcd722e2)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a432849) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63d4798b3)) (.fork (leaf 0x13623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe61ac31843) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822844f899) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xcbd9031e)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21bc3584f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe65c5250)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21842c857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x114197) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb7d68236)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b635469893)) (.fork (leaf 0xe21a433865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x15224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124818)) (leaf 0x3783f0600bd1742d04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622bc568ab)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11318f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc217c2b84f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x13c848))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3746a895)) (.fork (leaf 0xf61b43584b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f63cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdd5b324a)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c234467891)) (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x1662ac51883) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3d877) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x122814)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f637c6e8db)) (.fork (leaf 0xde1ac2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63cc6d8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2644a893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x129822)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d232463889)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f636c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb155b2b4)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x620bc1682b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a473869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd159b244)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1181df)) (.fork (leaf 0xf21d42a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac3182b) (leaf 0x110619430))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdedb624c)) (leaf 0x37c3f8600bf1742b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21642b819) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c460881)) (.fork (leaf 0x1422644b889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32829) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xea1942a845)) (.fork (leaf 0x1d22a453889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x114a27)) (.fork (leaf 0x19226444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd85a9248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619431823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e43b875) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x120890)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10e1f5)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe45c124e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e334658c3)) (.fork (leaf 0xf21642b855) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xb5563234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23bc678af)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd4da2246)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3446788f)) (.fork (leaf 0xe619c32863) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1322240c809)) (.fork (leaf 0x13e26c4781f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d239c718a7)) (.fork (leaf 0xf21dc2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3646b857)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c4f89b)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a23346284d)) (.fork (leaf 0xc21742681d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x5702e)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x128649276))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11d80a)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69853)) (.fork (leaf 0x1d21a432849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e2b45588b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15626c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdbdb035e)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678cd)) (.fork (leaf 0xca18c22825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xcd593242)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba36c668cb)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13625449883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe6dc638a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b234464889)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a824))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c43786d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043c861) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1be17c2b81f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4b81f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc3d802fe)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be33c4f88f)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xc21642a819) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x87)) (.fork (leaf 0x1722644a889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126645274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbc5712e0)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63d4798e3)) (.fork (leaf 0x19623445883) (leaf 0x142854))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12581a)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31823) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xcb58f240)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xe21bc35867) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba354668c5)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe5dc4250)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b63346588b)) (.fork (leaf 0xc21642b819) (leaf 0x12b826))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x10d197) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11b806)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c6786f)) (.fork (leaf 0x13224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd65a5348)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e31c4784f)) (.fork (leaf 0xd619431843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xba1340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1ac3284d) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742681d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x79072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xda1ac3184b) (leaf 0x134838))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc71873)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1b432845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f821) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcf597242)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be36c6b8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe7dc838e)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b232462889)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeadce252))) (.fork (.fork (leaf 0x102131) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2644b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb255d2b8)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105603262))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239c54869)) (.fork (leaf 0x2022043e879) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c336)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1be17c2b84f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8d1)) (.fork (leaf 0xfa1d432835) (leaf 0x12d653278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc357f23c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd618c2582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2c4568a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdf5b736c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a23346584d)) (.fork (leaf 0x1b21642b819) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x85)) (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xba56d236)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21a432849) (leaf 0x133836))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023c4768b1)) (.fork (leaf 0x11e23445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1541a815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021e43a869) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16224446889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x128820)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19e3346588b)) (.fork (leaf 0x1b21642b855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e27c4b817) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61dc3a873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb6565234)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4246)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x19e32c4784f)) (.fork (leaf 0xce19431823) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x19222424809)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xee1cc33857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21b435865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x6a054)) (.fork (leaf 0x1b627c4d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1cc32855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xd219c32863)) (.fork (leaf 0x1762b4558a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63dc79873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xda1a432825) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c48821) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xce595242)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c6a8d3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d236464889)) (.fork (leaf 0xc21642b855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16e27c4b893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021c437831) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb4561234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1a233448851)) (.fork (leaf 0x1ce1a433827) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123896)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be3446788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x18620c21803)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3a4738e3)) (.fork (leaf 0xf21dc39857) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4d82302)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2dc4f897)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0x1b21642a849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x4f01e)) (.fork (leaf 0x1722844c889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbd5732e4)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a432829) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63d479873)) (.fork (leaf 0x15623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe61ac31823) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1c22844f899) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x121812)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c678c7)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14685c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe65c5388)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21642b849) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x117197) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb8569236)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b635469853)) (.fork (leaf 0xf21a433865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124898)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be33c4784f)) (.fork (leaf 0x1c61ac32863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1be27c4b81f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c718a7)) (.fork (leaf 0xee19c2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x17a2ec568ab)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe3dc024e)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2b81f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x610a212422843084)) (.fork (leaf 0x17627c4d81b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21d432855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a855)) (.fork (leaf 0xda1ac2582b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2b44888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xea1941a825)) (.fork (leaf 0x1c62ac51883) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122894)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d89b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1298a2)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x78e20a8411040d077e0f18a4503fa077c37941e383c6080c37943658d5e0cd20e9c1d314650d8e50389d71316286a1b0c009141a26544f48a1c86bf28ec4e989e506b10d763cc879b148d0d6e4328aef10d10d6651d89cb15fa271a1abca2d011a0afc073434392962534102434190ea21bc104433f93d628ea19ec4530a5d0ce646f833886770724466833991c6082219bc34d03fd0cd634b894d0d050cce51986fb15b21bd2198c1110226081a197c5590a450cae1da83b303fd0c964338a34839328dc46481c911990c861d883af03fd0c7e1c68393040d0c4e75b8ec6847708ec68e430d8476346a184c23b1a310c1611d8d16860708ec68a4125824a30d2180c12518650bfe0928c3085fb049461742fb824a30b210fc21f184d0be610f8c2485ef087c61142f3843e3082178c21f183d08861108c0885df088460342ed84423012175c22118050ba61108c0085cf08d45d342e5846a2e92171c23517450b8611a8ba085a7047c5c2422f845e2dd2168c22f16e508c61188b66846f08c45b2422596ae08dc1128b48859308dc5a242b9920e2bd448542a38692134a150ca330df62b3437c429f8c7a284c3c8429d946613fc148c6910df10a3e51a84f5065a0dfa146c6ff0d121b72143c6730cea291a03ac07503fd0a0610685ff113a17ea12ecd2f1a62095e3fd832f146908ee68880011a2508ce3b087630eca1d9c104822d910e222c523422b839e28ca113c20d113622cc51b8223810601f2110cbfd041e2ffa10fcc1b0d3a307210ecc0b14fa30320cbcc371872062e0c5819714621ad451941259852084c61540f197a203c2005c00b17c62f4410e800b045208d45f18125172e2e9c5dc800b17ca2f045e5421d975629dc5d6412597a22e345368b8e801708ec0928235175208a45cd8233171608bc5bd8221043e088c113822b043a002c7628ec31615002e0058b18843b0874593422b84562cc2113c227167d088e1118b4e843f087c5af4221845a2db2092c2350452047c1178231177a2efc5d68ba7172e2e645c78b8716ea2d9c12b822504422d1c5a48b43166e049459a425796ae2d4c326423b97822f3a11bc2371666082c59a423784422cda11acb9d04222e7a114c11f04662e2208fc235046e08a4112822116b22d6c5a98b4716922d0c59b811f166908de1188b68846b08bc5bb4233846608c41168b6a846708bc5bc423196c2000c5b1422f96de08345b8422d843e08a45ae421f8446087c5a64223844e088c59e42278456089c597422b845608b47618ec1161108b60058b16845708745924229843e08945a5421f8446087c59d4223844e088c5964227844e08a47608ebf160d08a60058b14844f08745914225843e088459c421f8446087c59542238446089475f8ebd160908960058b12844708745904221843e2ca411082231d763ae4580422380162c3a110c21d1639087e10f82211d7a3aec581422180162c4210fcb1f043b28a458d400b944a2c32004c009158a002a10dc0091586002a10cc0091582002a10bc009157e002a10ac009156a002a003c009153e002a002c00514ae001a109c00514aa001a108c00514a6001a001c00514a2001a000c001149e000a107c001149a000a106c0011496000a105c0011492000a104ca2b144e290a103ca29144a2902102ca27145628fa0ffca25145228f20fdc9ff001507de407800683b7203400341cd9016001a0e5c809000d07264038006838f200c00341bf9002001a0dec7ff000d06e63fe8006836f1f6c00141a78fae000a0d2c6ab000d068e3548006833f1a9c003417b8d46001a0bcc69f000d05de340800282eb19f400141738c66001a0b8c62f000d05be316800682db18ac003416b8c4e001a0b4c625000d059e311800682cb17dc00141598bda001a0a0c5eb000d04fe2f480068277179400341398bc2001a09bc5b5000504d62d98002826716c400141318b5a000a097c5ab000504962d48002823f169c001411d800e1694002411b800e168c0024117800e16840024115800e167c002410d800e1674002410b800e166c00241098006166400041078006165c00041058006165400041038006164c00040fd8006164400040fb8006163c00040f78012162c00540f38012162400540ef8012161c00540ed8012161400540e98afe0022072c569001103862b2800881bb144400440db889a002206cc3430009035e1a0800481ab0cfc00240d1867a0012064c33b0009031e19c800481670ccc00240b186020002057c2f9000102b6179800881570bc400440a985da0022053c179000902960bb8004814705d400240a182e6001204cc171000902460b7800480f705ac002407982d2001203bc167000901d609c800080e704c4000406f825e0002036c0b3000901ae058800480d302bc0024067815a0012032c0ab0009018e054800480c30294002405f8146001202ec0750001016e037800480b301b4002405580d20012029c0670009011603280048083018c002403b80c20012016c05f000900ae02e8004805300b4000402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3ae0758a2c81c7038c5164619841600ba0eac1d514650d1600283448a2b085c28a41d183a228ca0d8c1b1146106ae0d58a3080e3000c03841ad835a28c20d7c1af146113462688a388997132c51c44cf899e28e2309c20f0d050bd600382f487030e0451a460d89a628e2301c6db146117e636a8a308bef1b5c51845f58436286a1c4c389146917ce1bf8a348be3271c51d45ed939628ea2f5c9c3147517164e68a3a8b83272451d4583938a28ea292c52514750bb610685fa846300242c1403f807e170451840bd85da02f45f88bf317d22f9c5e08a2d02322f445eb8bc504620b8e5d58641175902f61718bd10b8a28b45e08bc504622eac05e8bac835306a451845e986a20d4c0ff45e7947627b439a85668bcb2414579890a8bc731b43838c6e8bc311740ff45df94661bfc14845dd94660ccc0bc87030411176e47788f7148d16862d08b5485c70b8c5ed440d881a3a2a2ecc40d1d1117161718bdc8b2b16545c0458f8b1e2e422dcc6f3146509261228a7f04910e566c183951b0916de65d8769197916d66e788e51ba116ce65d876f197916c61aa89068b5f1c541008209000a081a2d6ccf70f8233d22d5ccc919762a6c65e45a99b0621dc6c245a791e2291a2d2c617013a1d4a2d1c001074e160227fc4ff133628d2039c07300de08aa2bec3410afa08220ebc1d71465104e4eb89d3148d103e47088dd148d0e9651680eb14b6039a1c2c5bd10790b9616082aa85a728cc34d8520846b054c293413b8276050441d4229870a28d2110c20b0b6d087e34987630ead087644e889904090496209840f1489047e6c183a51b0903c64848af71209002e10e85a3024a087c1178c1904420b94169800b023e08a411a8bf917ce2fec5d58bc101e22eac5f38b7d019628b2078cb85173203c45d68be9171e191a078cba7172a2e945dd8bcb01e22f7a169c2d3176a2f045e442e597820b945e58be100162fea2d1c1971885087662b8c550b46311410e8c468b4708bc60a82f906020bbe0cb8c40845f0bbc2d182e317c208bc1728bcc8b472fdc1718bdb17a22fd45f48a7917cd0b8e1178bc1179108c61128bb0845f08941698bb6844b0b8c2d185a5045e08c42d082248b4b16545c145a38b1e2e4a2d0c5a116a2175c5a945a1946a16845a985d516a116865198b5300ae2d422cfcd03000e34122cecd3d000a34fa2cdcd4b06aa35322cccdfb088e37f229dce5b09be3972206c40d1d0e14ec742440d881a28ea2cbcea704363aa2173ceaf00123ac2172c2d317760b9c2c78229172d0b4e17285970b2a0b4a2cbc58f172916565be8a2d011e2dfa2c9c69b0f5a1d6a2c8ccbb04fe32f22c7cb8d0c2e2e3a2c6cd7d1b22364c6c18d851aee2abc6b6458b8d361eb41e34589810a01f22c3ca3b1386241c40d83f08b0b08441034581864e0d44183457f8d221bda2bec7e7108915e63b28763068112ae71f84ab1c8115d651986f502f20564104456d946e15b457c88ce8adb231c51b4179946614840bc86f48ad728cc3dc86950a4115a66e78dd1082e23e451b45679476270c57c89ca854728e427a82a28acb01341bf45638a8609ac12244a389ba116c24044a18942128c1034561817e03040ff455b88de11b40ff4551946a0e24223453f910a223c1044355947220841aa8a3482cf19940b386608a6b232451b45338a6e1164297426984d2081a296c8f511f60822294c90d15aa243a293c24314c6091a26fc4df1471148e1aa84ce8a431bc4519451f9472134455684ca8a270b6c0bf82b28a231564297450f88be132a286ca131162190c48244918e361c7c52341cf946628d424884fd085a0dfc0e780b30a1701e410343c591620f12284c8190409141e4578819120d10367428e87081a276c51b45058df22b2437b450395020752279c7f1089225e44bf8a46806300c45164383870628d2278cc73191113ae65d826d1979139e35781fc89cb18243ac44e19472119427a84a489ab234451b44c9933a12a225fc7b90c1e1ce41fa44bd8d2a1d4a25dc4b1148912be4b78aef12e512a651c84c915721332226ca3909ea113214ec4fd053912962648a38893f39bc10b8e70893b205448644179b9e105c6e844999c7e39044c289870411125e6d38dba892b381c10a8e08891f3a44247449388b21492248ca3509fa0e0a1ffc3ff1d35123e1ff8e988883110451b4447927e111c51a448d8d5e1a5c1be448b93d22794523445388a6199a23fc1cb03b620ea22ac1b9037a20ea229cac90cd1113622884c88897283c4f487b7143911264b68aff12e111061e88aa307a510fe38086f8885b28cc27e81d288571c043828a46885338fc2528e40881b3a142a58e8687ff3a5410c8e9687fb206445787df0fb90fee3dc83f487f31cf439d820487ef0d0c4e143f593da1a6c3a943f18e721cdc10243dd902a0f720ecc1d914650fbe3ae8ae70ea90fae49a890887cf1bc456e86f287cb21c44398a4687c328c436b8add0da90f7e2428aa3090d0ebe4c683ae86770cec51b43dd914e24b448743c78e6a27b43a943c5915e08121e1ca35070e2a9c1c14387870e28d21dec73514750ede10c856a87630b6c15943af88a2133a1c5c34b068e07fa050c481091202842508206866f0d3c19b437d841e1cbc343868286db27644e243698d320812101c2bf055d07f651986970de1)) (q (ReplayFast.packedGroup 6 0x81a3e9c5bb044105ee0d2817b0eb504fe41e813f10891f4619c82090fce18a23e7ca3903121f3651c84dd0a3d1f2e51d87c98a7a14923e2c7c51471184630882ec8f8f28e40ca84a48f8b065427e84a485770aec16582ae8f871a6c30a89f70ea51ef63ca879d0f211eee10287a704411a4e349875a8f6f1e543c2c6b10f2106c629b8784835728c40d58a7b036104b651b831908220f52095c12d025629123daca3313320b4a3d3c6bd0d7608123d0c18503fd1e7e16a82b48aeb18ac31081bd0ae91e7635c86b704091e6e51983330e0a1c04245478d8b7a08823aec20906821fc431146058c121d942a5c75d15b61d620f6c54b0a6e17020f3c1e703da078a281c6050bf5074e519850303a51e162a585828f07132c544860c8bc3116c2f0477d86220c1a0afc15f0c3d1dd60ee81e1040d1dc604683cc8cd3027404086688a1f136c287476d806a066430c476b8c6a0bb221cc439124628da3a4ca2d007e247448b80e30e8b023451b41a7834e06dc4b547419bb2376c20b8dc31b5636ca39eca37122e14d21b1c27d047d0a8e26d8a3908a20a8a10dc91b04361e6c1b1472389b60d24267471b8112039a38bce211c691c567108e308613385c6f983088e23374c6f146a99b5e3712353cdaf1b811a966c48d9e8d4735746b9459f9aba35e22cdc59f0b351a866608cd48d3f330466d449f893e32aa2d7cc97195516b664b8cb085f70bec6444197832e31922cecc4b18c90c0e0cb8c5e85ef312c62f42e184ba16b46c5425d84ba16746ba425d84ba0b8417b83031a4d097612e8d5e85c316bc17086a919d916be2cb86a719ad165e29d86a5198514ee24f86a31959127e24f86a11931127e17d869f19150bee17882fb18e90bc60cb82f118c1088e10680130642088a0cbc2e9032e3132017c00f001a082c026838b005d0ebe1d78a3880fb083405f808300f90b2638681f90b5d08961128bd70592165c5f742e9844a0ba429d8bd8881b127c20646b5893e1ad2355c6ab0d691bf671e8e4c8df738ec72646f99c7a392a37bce3b1c951bd670e8e2c8de7387471546f19bd6163a377cdcd1bbd1bb66e58dde8dcb37346ee46e39b96377236fcda71b791b766d48dba8db735fc6ca46d99b02365236bcd811b2d1b561828d688477338411d46d199c608ea367ccb919991b2665b8ccc8d8b32e466746c39922328a005c00b19011b060058c7e844b1b041128bb28d832ebc5e342e79d3e0b9a180ce9d05cd0be674f8ea285df3a7475140bd817a31a2168c0bd18cd002e05e800b18d508be1688c4e817b1b04177830105f202f41178c168d830b4462946bf85a23142173cea105cd0ffe74983fe881b3a0c20646b59d0210322ecce7f0bb11ab673e85d8893f396424f46ab9cae127a2d0ce550b41166672985a08b2b39442ca458f9bf2163a186cdf7061912566fa84950b32380224ac4951c1916b66b8859d84ba356a182cd2d06090bfe69582fe85fb34a417e459b9a4a0bda12ec3030b361674691825d1a6516762ce8d408b37166c6a7423b99e608ea179ccf105e50bae67782ea8b3f33ac17043038d520c0c2cf8ce90b5a33e22cfc59f1a0d1aa666986a7997e1a9665486a3992a1a86643869f98e20bee62e82f1832e3122174cbed0591065e2cb819705f60bc46078beb05d1065e0cb8c3a8b2f2f5429dcbaf178508de5a1823686272d0411b42e786260b9c2cb8eac85cf0b9c75a4313862614ec2cb8eaa8a770b9c759449f893e39b429d8e62893f127c73b45a18b4239ac29d8e608b43127c73a45958b2a39a429d8e5e8b2b127c739458f8b1e1664702458f892a3842186c30d0b32380a186c4951c1d0c2618485991bfd0c2624a8e0a860b0c14184825d1a750c262ce8d48860b166c6ab42ff85fe0c1412e8d38860b16746a342ff8b36355217ec2fd05fe097469b42ff8b3a351217ec59b1aa50bde17b82fd04ba34d217ec59d1a850bde2cd8d50847708ec17b85ad1a010bde2cf8d0e85e70c3417985ad19fd0bce2cf8d0c85d70c2417585ad19f90bae2cf8d0a85c30c1417085ad19f50b862cf8d0885a30b4417f80bd18260bda168c197187d0b2616482fd05e60bac60842c9832e30f211bc2e10b1e1654168823705921682269c03f1459133673284ff1ccd01d651c8a15099a134c0ce8074827b083c0c8815f02791a2e15e8151048d169e6e78dd10ad2169a341c001103a1fd43ee468183120b922fdc20d0bfa17ea300c20d0c0217ea2bfca330dfe15fa33fc20d010201f22c0c0010b0119f61078457028e04f2339c20d013a01f2334c20d00f9199e1068083075601f2273c20f031e058409e444b89ce28ca1fec00107f90026004844a851b0a34518465d857e0aca19ac20f06690d9610783648b130314106809b0756162232ac90715a6243a328c2ab150e0aba246c94d091902d610880b48c9b1bd4519464b8df628ca295c52b1475192600387d28c8f1be451946338dbe28c21e6c3cd146d18c600087dc8c5f085c4d4462d84322812315c861146915ee10d857a81cf039c5164629919e28da313c8cb146d0d864998360860f00041834625919a28da2f7c0030bdd0d6e1ad8a348c4721ac51a462190ca28d230fc20f02790f2e1e58a36879f0f3c51b43d187a228da1eac3d5146d113e10a844e87a70f4c51b461d84261ab230dc20d00f9) (q (ReplayFast.packedGroup 6 0x226c466499f83fe158430c485d90ba20e410440c5818a267a25dce3f1c8212ac25d4745945a245c3a246458c8a242a4cfc09b0c35250e2598207130a250a4cdc7e91c4d264e27e822a92f3245c3a2897892ef141c483881b07f11c8e27e87228c8b241c15c844712ed190e32286430409263651b831907a925e648e891707a1101e1a48a34880b101c552840492ef0d5402d450b835e014c28543d5946e0f5453283ce818f031c1ce820692eb2474483497184ae0cb44b5c97515b225ba02dca351466012427e838300b610b2047c08f145925561c1838709fe095c4b5495192160ae42a849498e6a27b44e74947800610841034945829209024a1c003041125061628240927f062c267493b8742291249cc91d122e0f323fbc20506861fdc40c8630926715442f2863c925f19141e2492b946a16a46c641cd908a04fc0e682088c2318dc308492593da17aa197ca3b065d07e66368c6f03f2080410340998482026412247b78f661eda2ebc09d0ccd124e51d85370925015e02b85d714690fde0348063047d0ba60c381a8847b28ec4f683f6847308f411c848082330894174811917a1203e31c86b90b9e1e321e5ca37101e0f2a459ca37011a23942a4880f95620f32406c53d07991fbe49a863d12091bbe1098208899b133440688b31b2636946c686ee8de313343f746bf901a1bc2184c8b3101a0c222cac4cd0b29125640684948b37203c35f45978ffa166a17ec7fd05f908de40782370b2e336a17fc7fd05fd1b563fe86d485a3203c168422f901e08ba0cbc237101e065a05ec80f0179097640787fd046e097224fc80f046e127a29dc80f046e14ea170c237101e1ff41708d9e860708dc4078302924708dc407859719a90bee407823705f50bc6407823705e10ba6407823705d10896407823704491b0e00586c28d571334355440d899a103235ac4cd0d69168626685a08b3313342cc46f591661bd2379c8b30de50c36406830c8b1f20346f6858e923722cc70c47e99166386a18ec7e9063a28da489c1630c3d240e16b865c920318dc458890480a706a402981ae91ff063c0c981fe91f328dc10288a30fc614d247bc19b033a07fa477c4cf15161832475ca31058206240d448318fea20c2313c62715d61892451c8a1114608120e8c1d1151207620ccca3909fa066425248e9946a174c4cc862a884732ec13e8cbc8837106c2118a4491cb28dc04685490795238615f865091bb27b434d875a8af328dc6d684170af123662bb890a91af065416a82b091ab0b5c05d82ae91a708dc40782f109e20bec2f18c5a87230b040c482b2871f0e3c1c88a4491a302340478534919f206c466c917120d232e51c84e30302133a421c5491085232616a82b2918f35bc51a8d911b26230e1ca8d771ab2358245fc4cd1c72218437e86b50b3222b61ff86ad091e22b245cc75515c21d4a45bc7af0e660c4a3b2c7650c121d5a455c447126a17ca360c08d1459002e40786c1116e316445a88ab001522de168800a916b079462248b39472384c22f8e14901f302c0a98c0c899b133451c4237846e28b23fec7fd101e28da406c80d145922b675282e6915708bc05e47d18fa228da452c6370c1e0bb244bc63b0b9a1e3244ac5e3188d224e518803309ba05440d44879830e21e2018c04300621862442c431086e291242ac91d0ca9144e05d8512825b2154096820690ff111c498840a844318ec2e682208fbf1f7c3f6863082332fa408c8be68a9f153c4b940c38186241a43ec6370c760812405c80b146d20ae48b882a90f7013443cc0330c3121ce0ca82db055121c6194830687cf0f9c519409394661bfc34885b880ff024c03f454f838e25aa298c54f0a6214ba337c66f0cda291a435ca3903121374265486994661bfc347864a814b0294103486794661bfc34782a090130d0440446ef9b4636e46e386ee900f27b40944633900e21121cdc39b040d0a3651886ff0d120a34563863290cb135c52247ff85aa1ffa331c16902e2198a431c6ff041121867238e49085238bc71947e18fc218c2421c08d108507ce63681f318dd217e34e875a90bb32ec3b98cbc90b7178c62d82f68af336cc6e18dd489cb0d042bc84e48627183c3a942259782089211bc313007e08da42ccd611aed1c66636871918dd215e073804501c5215651b8089082a11020f2cc6d03ca31ba429cdcf084e3742428ca31040e1dd401b81aa834728cc34889730346191a427ce231c6521363bb820890930bbc180413994660b4c34d8138908f324c64d419f94661a3c3ad819f0c8d210e0a88240907b14e4297483999761ddc65e452d9b9e14b46e8483582e605b4312483382a2121a0b7c4d502de14d2418c7e30c6120ae3f4813e9043204426e8a30902316fc4c687d8901f347c18e8d20901b37bc21c8df08ffb347c3f48d208d0b1a1430941398272191a377c6ef0e821bc46f386f3061a1ff2402c7611009202e3f38845039a1352404c2090afa1f9c403cac7108504a63b1869282472fa45f381230252081a402c767148d200e6e38dd880ff01fc30d48019bb2379a3ffc19505511ff637b8e1b0fde1fee7138e371c8d1fbe355859907fe1ab4177848f0601144e16085128fd71d9410447e585ba29123eec6af0d6608123edcc9b195d1e0e3c18a388fb320fc57588408faf16f410247d5868a) (ReplayFast.packedGroup 6 0x131c51c857308b21f3c518872703b6071c0e58a1901920d5431883f11061032654c860d025e28e42b984a90336032447b44c7946e245c26a43fd8ffa15dc26384a9031228c40e383fd07e2206c4184aa5947211642b987ce954328e451d8459039607dc2b98aa1154614dc2954aa3946e245c26a4aa1947611644f0853913f92a7e40d8830953b152426e815114f617842434a9b8c2a236a263c735147215dc0e381cb06aa0d4431883f1153611742638a2114592a6e51c85770f9e28c4418412f89be0ff4422847f025e0fc254cca3909b611644774a97832a1e7a3e1c7b90f8523d651b831b11650ba6518803305d11bbe21088f50ddd0286103831901412a561758cc519b12a4e1d381fe88031004558840295232a442f5470d828e12022dcc70d0b711d760b1867c85d71d7417545978eba165a179c75d05e51b463ae86d084771d7411d425d8eba0972170c75d05c114d651b89d90a692a4657185c48ddf1bbc1034575946a24d42ba4a8f857e25da544c5730ffd2a1e3dc869b0c1222e2541c257064e23a21d6c3ad113e28da540ca3908a229f626e84ce84bf098412f822a8ff70af43cf46f1878a083c43d46dd89fa12a22c6cd611afa163436b8da50dba36dc3718dc7073e376437b89f50ff61bc22c6cd7d0b190db651d889b06d929ee0a882bd010a090253cca3b1426229c2f5409b876a026c33f4a778b6a36fa423ccc90b5616dc423457d868215f42df87d894eb1524120445f88be28e23ffc8d714e61ffa38ecc6d0e3a31ba538c917102a14a2536c93114c929ae3dc869b0ebd29a643e89a4873738fc72089870ce1047e6c18d85023e0e6a533c64b0c8e015c27f85f294cb21f4102881b1219294e48b8a5294c71e4c3cb8a4694bf00141044a5d94261cb43db49ef80c627ba52dc4f50935295e133824694ab173450d4949942625224e0ca131381294e496849c94a309ac1328a4485031cc41404229946a0e2452f8228949f1cbc3988204949b360c29f8d8494971f043d6820294931a643094a43947628742f548ed8fce23b4314475d99ce0b1c67240bd8eba02f44a18c62817b02f463d494398da31bc62d8a8f18b1204e6cd8d99075a227c51b46719c7e250c72041758ce219dc104416582ca05d4102474990821d2442247c989fe13d44b946398d3a1a544c9432194760c843e44635831a204a045c6350c720812033c20704d2022c02fc06300ce017c05a4a418746187a51fcc470b3a28c463b8c7903ca316417b4a3d857a0aaa517c7e3043a18c2515c9ed0e4e04a43f5875a920b19041e28904945328cc2e98a1a944f1f0416a8758944b1254511cdd51bae16d46df86a694430afc2b082aa943f02341204a1d875a226c51b4a1b94661ee416941e983d207c40f149a1997609e465e499d8a9a09024bbc2ab14ea0ac24aac08111ed1b3e51d85390a55032648e8917145a28dc2b082bf010222cc2a483ab10ae01fc22080c90132081a362c6cf0d8a32ec65e8cb31536329a488c3ad0bc9232648b889b1221223615f82b4889728cc4cc844a8ffb28ec2c18ae70b891fa63f4857714711fa650982aa8deb065446444e78292139a379cd83111a36122c7c58f0de90bf62c786f285d70bac17e42d185a231ea3aec0bd18f91bd63f486f4860b1fa471442ff85fe1ff41828d6a8e270bfc6b3470f85fe3592186cde90619169e20b8a370a5a1c4c38785a6895f13fc51c42c7858e28b21e1c3c312a90dfe3ae8a34839f12bc51a897312de267412b837e80b7016c0e7489795d225da43dc5e903fe17844d04611912217fc30847238e4628e23b8ca370a921dc2418c6b3112d204e05c887a8edb204c418434f869e1db2111c00d0445119e1a88466915322a43084943896a250a50cc45b074e0c442c046278c4e28da0e8c1d1146521e6060887891df23bc51c4a118e521a1c35b861285470a8c51c459d8b36167238dc71b1459283e2e08a0b8aee28e2502c9eb0b89280e2f0851e94031f3c51849ff93b217024feca3b0ae614924fdc355122e2432438c4db0995119e233887093eb379c18649f3832627c602786188d7f153c10445d5857e09121d1c46108c607fa1cfc6bf0de50bee1cf83a31489018617882fb09e2079462c405780ae1754519405f80be018412249ef945a021c1d2491b9baa125648d8de5092916c648b85b083eb31b40fa8c6e80cf019c036824480c7018c034824490c71c0c43149e98f5e1e424f3c021003e048c51649df93c20ae448b89de9003200418643a39b060e8c6c2439f9b0a360c1cf89e58b5228d2388cd83155e36121d1c877074628d2184c7110611278e1f48dbe93c3227c1d48a3693bf0ea451b4509903614224eec051146514ae51d8525156614aa310ca35126a174c3104993946606544c94661926a198208cca2d178219045d6811893b7060c0c381fe937f26ec4df865481ab035410340658482019412349cd994e16dc6578cc4939713740a88549090202bc2b08a2c93931524046824a938f28b45e081188ff71fa43fd458d8b1a231a4e2c03703c206ca134c26704d1270e29e852e933f0674006834f006a267a4e0c63d1349219626c88648b57332c2d58ca7195d26ce48b889b119e141c10249a98752156429949a7856229cc15449a5914e24c42f249a3946a08a4552838293430c9c1d3877c919b)))) (q (q (ReplayFast.packedGroup 6 0x174c0b3413782de073426a4133826604dc50d4b43926a1ebc3028b41946a0d041bf85c906b50c366ea830c965f0ea43e54575946a28cc3d989350ae9296651987b314b12b463898d7a959b2cbc52649c78ab6271a0a2c1850289144629e83a90a212ade29f883a8603190449a890c85df0bbc18049cd956e1982385c9cd160505d65f4817517cd1c26384870b148d2b0e11282f694e335ec533cd9112d5290629e808d048904ae5f4812b17cd28963548a2481b303641918402925b24b45384a2f808e01c24cfcc93193616b456145979b9237621fecc930a761a84562859684e30ff4138838e8fa732ec65e85910fa50b261648c6c923f004c52048ed9032042451748ad946e247c47644e788ae139a368c011001e267a17fc6d105fd08ee11d82fe8dab1b4436a43ff84761b5217cc3ff05f10bbe1ff82ee8dbf22b436f4a5d915a36e24b5c8ad1b6d0b461688ad0817b02f456842f399be0bca40bcc791599203e4b58a388e4b0a8453341658c7a297205cc45f0aee134205bc89d0e4900be05c802e813702dc04d406d902e203a035c06d00d504d609a8164967f059c1a04b2d97d22f9c596812295972b2c72049238a7214923fdc17f0ff5165e491859695f32be471f497d92fa390259ec7ad16771c843c84801998a1a7a175cdc9100108de11b82ea8a5714dc2954b3987460b8259bc4f10b5929662e68520909316642ca884892cf27dc30a87b90d3622e24b1c96712c622e20d6c1af14b206b251fca3f15992b5e6c78ad686df0dbc1b34b358682188258dcbe917ce2c6c091432584ae0c92244c17d09112cce02b8878966318140948208843f2b3c10f4b2f8426047a2c2ce3f1c82126425a84b30b092cb60028174917f22fc70f8e2296570c1471b4b298fea23a2495c56105c91c4656b871112552c9e0198a2c964b35dc58e4ac3958613ac6624b239b9e374420ec41d084a291255dca31007a2aea377ccdd05e5109e21386ee85c70b8c17b4b2180fe128258fcc7715990b261648c6e8e4b17fc3924b1d9b1a2b5a58dc21302e92c6651d89ed07e2159a303c6070bf52c5e48b864305712c5617b84f09627245c32a47258e4a2292481c0bb12052be657c8e40962313c464e4b0f89e216ba586cd831b0a1bcc4448a468bb3373c6e888530ddd123e2ec848e8d7f156435f48fb9ac635da377c8fb0ddd2c2e6e18b099b1a2b5c6d941a38272068a02cc38700b2100a583cadd000a2172561cc9d194e27346578ac2960b370c48d4b0399b20baa580c4f1193a32ba57dc327060d1afe1d1883c8347068c35f4af9896612d41034af794760e8c367434f809602e41a749c7938e07fa017c035005d2bd6195883c95e3140c1024aed872a3562352c6a30d492bae161843b0af52ba612b8448889728cc2e9844a8fdb052430f47e18fda1f822eec5df146608242e385dc856f0b3415b82b095c33164519830315c12b9e2d08054909310342ec884895cb214c10384219b9e10846e84ae189e2225403049479b9e374442989470a59091e30f824d048d2b7665d8a7f197905160a2861e906b084410441c9839220d410447eb8fd6082256dc14711d52b666e7841d1ba12b2e4be8983148d0c9651a83251596188a424c3ff091e21224e3c32b0b011ab6356848e92d324c448648138a9a1202171c2e3138d163640989690b19018664182e300c122fe4b488be899b204c4b484cc91a7320c17188d28d4b204c352423785c6320c11b46df90261b7a24bc813092d065e1718196893f0b8c641849e8a770b8c641853a86070b8c181492385c6320c49142f185c60bc2112c2e3044913c664184f08d87320c361400b9906002c6488ca487ff25a41ff448f92d2123a56bc8131b452b466418c8e959b320c64648ad902636923f5ca350fe20dfc56583248ec71d8c3f5444f828e187a170c1510a7212020abc1570c3d0976641881305c6097435289f905c101564b486b51159011602a8045089d2b162758ca69587331c64985ae94870ea452147d384ea29122e1c5c30fa51a7e34f82ea958324d45384abf902a1fba55ec4471262100a55dc4e9035103560a48a7480d70364053820680b301ac02c80d48463110c1184ab78c1e2a622bac1670ae927fe51d889b13fd2ad60a88a7493f335b43888d6e92d33a344fc8e8e8b5732d42d541e992d2259c1ac41e783ce07a40924aaf8f4e1ecc3c841b18a6e28ec2a681b115fe170253fc27d04f2081a244c14702bd12162448a7f09092aa61348248954f13e42768a509547015c2e889a29543021c1244a9d933638da54cc81d103e08123d0c43d14a106360c687a08d431a842cb407d813a0eac03e4a6f8d021f3c22e856092d7178447b84ca86131a9c184440b881229bc20548f583c60ea41eb48a385ae062416080bb0ae60ad20fbc4590a72071a0dfc1bf03ee25aa33dc43511e919e65f48be70cf619e4523486d829204f2419c81506aa1f1451a4831914628da0e5c9c705c506e60dc81cb12d518c649a886c898f1c3c6bd41c789ba20ca064c0c912d6071c51c8a3b08b215cc36744af88b21b3a1fec31f04e60e3a0e3c1bf03721fb439383f1038e28b415f884314622a7a0e3ca3711362a8a097c5e111dd032634d854f133226142578aa114721cdc39380c911360f1451b820b153a28c454f40c9947228d41fe81cb03ee) (q (ReplayFast.packedGroup 6 0x2b9a052c05301492e9651b831b0ee12e8e088871a814317b42a680a082b7074c0eb804902b52e860eb803b04552e7e31e8b9d926a03c25cdc41507a1031604180c49733111c2f247839472136c22c87828aa328d4223855114c20e1a5cbc4df0995057e0c7814902bd2e560c584ca966b28d440a8b34962b31645198a31188a178c58a4b938bd2138250fc2bf0a7a287a5c8c53d013129b608180fb01fa29b2452c73911492e3e54f848d04092e3651d872713da0d621c1c6b707052dfe2da8dac866b1cec19a4b79811a28b25b8cdd709292dae08387f6969f0c7c1e14adb90ae078a3e5c89b146e0c643e54acb872e294243fc411064621fa341c343040a0f143414ac586aa133a3fbc8a70fed16462f48590919713f41a488ca94fb13743864927924e24224afc4fd14f91ec63d8836091731ebc45c41e19466060427e81e091eb13f44af44a382a2128a18ac31511e925be40a88c8910328c426e8ada84ab20545a741db837a076c4b7423384aa22041194a7988da16024f8c8ff13e1211e64d8cb5108d1e36102887d0f19286e20a8095022202d24e6c0570ba60a3a4afc13b14fa28c24a9c31b07ad24fe2b98a0e80ab166402a493b8a76286a492cacb1c7d06b60d68a309243117c22c85f091ab02044a048c188a212840e343af89ee0eba30dc5e116f10e0651c845109ee13420fccd591399015635a80550d5a285c17741f3946a0e045568386810b021430d41eb98da31bc0fc8a310bc628cc0f981ea912728ec39a892491171cd42f54883875a1952412ca3b13d629e23e5ca1d08220f5234fc1e307a9191651882c5112507860f0804903a518064f686090ebd157651d85730f9513c615f88d4846f072c2cd8c63163e0bdc278899f192614ec11b8ac50d3d10664d08b2c84ab2014441823284a718f459d413b82760d545b5863d119a28ec22c813b16d60d5431e88cd147616c444f8573124504ee49d8a3b02762dac44d8b7c827724ec5b5813b08be179a02dc04f00b504ee09d86b109fa2dc435b818b0c7a24ec51d889b16d624fc39184df09ae13645168917112e26cc2c189d10a9a226c48b863d112e140c2f289371252111c5bf85f50f5e183c4528921057e0a6c2b886011182053c322824904a61dbc538855d148d094e2a5805f04a6095452883230832100a09dc93b16d604ec22f85e681d70204075413b945a13f409d84db11dd04ee27e88ef057e04ec26f893b147618f444d8917112e2dac16a858313a227542a685e5126e24a427e8a7d119e23343d7823d0bce27b43e2829f032a183c300892114c609240a9826d04a229ac3af81d712a6257c2488603104a18ba09dc93b1476226c5b5863d122e225c2c189d113aa179449b8929119e13f43d7823d13da1f1414f81950a0612fc45b860f0c020bb414d8a6316de191434e87590492230411581d714e2015c24885bf111604ec2f74b8b8a820eda5c4c92909212e1e342805e928305444a047d38fa60e5c13a4b858292149a5c1c9171703142432a493b88b224ea496c891125929261a18a4881cb11dc07285268c271a643ad4279829e09e411f4383929a184a059c383016617ca374c7c10dd10d8e043836296771ebc59d493b8ae61f123d0c4970dc50e363d083888323004c00b819084e30e341c98270832311bc0c8415b82b6081a1cec269073a29422c8c63503fd09d665d8cbd0b222b7413a839d12752dfe4488b728beb1e5c2fa4b778e321c741044b6b942628ec22c8b768fcb0b343f2427196d609c25bbca13142e1b3a335c355122e14a22aec5bf16ed05c60b8866a86db28ec3968a1306d908c62ae823096fb28ec3968b7b93b2160a02fc26900be081a23dc47d08f6149a5bcc1ff10d9248639a860f0516180412041eb83d6081a2fac9210be92a0624a8b0b1ba928260c08a808beb28244ea85f4870b206c1c24b77911620ea48fc14302aa247a5bac935153203c253ec18114f92dce498863d0bc92dc60c584a896df137c26746e98d3a1ba41154b6d8c26054c2434b6b84f609dc1034b699c9e16625b3c08701d51fce30a83390fe627dc46d412794fe149a02fc08700bd01c6093807096cb0fb41f485f287b70f641ed85f296c7155411840cd840e033405a4b61922e1424486485b8b3a2c7c42d88168d1b053c29380a7090d1a161338b6083331a34342419189fa06640c884a492fb25f471f4191832207fa5b0c14f0a4d2d7e06882688edb252c3b645838b822bfc2c14b5d998a0bca538c77314be29fa447c70f14e116366bd86d7092e35846bb84cd16ba16346c18d850426223c2964b5d9af61b5c24b8d610b1a35dc429811f09992d0e51a88150e422d0a4ffca3b142627fa27fc4ff14712d6e00d8019003a21425accd910dbd2d5e35085b707f92d561fe849f0b6e1a825a9c1bb134d15d651884dd14620af42ba4a5594aa28ca5a8c573113628ea5a7caa514692d3622c87cc8a9f1d4c2a7875a939b28d46b685a90d49153e0b4854e8aeb05440d742c99072108c164456b946a28cc3d6863d0ba615ac4e685749697047c1088a4c969328c426e815111d52d1e51a8d6f072a2c922a7c9730a9e05ec1044a3d9462062451e46618ba6198217cc85d00062b72173c2f905cd1cf63f1873c968b1564195852e967f1ecc51a88150c7a24d431085d3167d286e2db869e839b) (ReplayFast.packedGroup 6 0x1bba3c0c795164e28c23bec93512011dc619183c68db3234c2d746d78dae1b644fc8d7a8e57014427e85f28c5728d449a87f5153218aa394c99914510bde0e582f6812b044404a810e8d832ca451a469398c62c7a31fca37024a0f522fbc34d060d10fe51987ab087d17262a486848b571eb43c240f381e629445c54599857e0aba2caccb31991163648e8770892728d46b685a916490eb651a86411122294a1b9c71d10690dae2218a44864b155c4e142a7965e28ea152c5c910e90a2640d822083af178c51841558d36277457040cb80f6075a03bc14f14ad01ce5188151157501be34e8a10805300a451c845b08ba1584516402981960d540378a3500e61fbc1d68a2d00e601bc51a863f126a0fac48e80bf054e01dc51b832500e601bc51a80cb00520d541528289011a1524459831103fe083c3f68149120a092c51c806d00f628c45a48037025904f627f84d080ef01cc0658355054e18fc46686ce80e70a9c50986ce80df0a9c0378a130d9d01be0658355054e18fc249858d0926032c0148355054e0a9414c863f064a233451680bf064a1e1c3c083551472147c3e78aad0bd228c435886b914661bc40d88975027a01bc03b847708fa01cc5d083cb06d60dcc0f180890fa904f630f813d0d3a27b445b823d0f3a0d0c50f87df0c3e04f434e815513da28ac2f580030b29163651b8917120e226444e858c8b2b0ea45cd458d8f3a2802249ca2d092628dc0658a3906a20a242b0852b0c7e163415382a50f9916365188795167514ae04680d48927032c1aa82a70c7e233436743258a5628ea0f3c7950d8203520adc537067902460f3815a80ef024403b81d686430d0c4f540cb854e28e40658a370642284c51d83a909250c8651682a710d628c41908795054a12a427f8b971472032c51b863f0b2a2bcc2c68a330f8a28d455f806d0b320f1450e820f0d6e1a1c2b085f70efa20dc19245999476277c249459590d628c451c83eb146a1f1451981650f6e28ec24987290e5627845c0458d8f2a1ac459e4321854a0a9c2658a39019628dc31f82890a922de412080d508fa28b406080bf0642284c459887b123a28d41f5c81507d5032e0658a2c891f07740d5440d8ee61a4a0b7c065014904664388a3881970a9c152863f0512030405d80bf1bc22f4408c859b017a002c5dc8a391c9e12a443584db09fe28c46228d5910b6245c65086c50196227c44d892281972b0451a8d6f089a23d47178a3318b22c543d986b10bc6327438185df0b561b542c685e30d621ecc26d8ac11ade28d448b8d591bc218fc36788971382284c46685f502ca0a7c6df85e51926267c3c9893712522f0429c82f3124a1c3c6bd86d7019624ec6b088c71aee208c29689171b56125c371896b1b8e37644fa858f0dee387c4cd8e371c8e166420682ef091e16547218e331c4612546ea8dc31b662c746c2816f1619163651d8e79112e270450985f502ca0a7c2c18dbf0bca324c4cf87930a9a274449b892917820bcc49280cb02ae1c3c49d869d0fda21ec6d58e1f0b19208e04680d510f505be41189d102dd032e5f38b2d019602620abca330f66055a5dcc2a7054a132a0abc42b0c8d050e0a18156950b13fc54249138292244a5dbc18b09492e6e51b85370259199651b80891735059e0b38665028208225dac349176a28d236ec3490db92ed61aa87ee95bf2b7c2fc467b90fa142448444d58cf628da0b7c16f09aa23cc10443a3874607fc1958bb3861e2bea19ec557067905a63ad81690ea52ec631e893502cd2d0e2a685490a7228dc44d85828e0728cc2e3870306651fae51c85e90f8904a651a8605025213943f54a6196861ebc09441d9818200d44f841d79466075c53081d8906b1c6441a81ea9063023c046883105d927a639a89e88af7229c4f542c3858615ea5d7c7c10f5a0ab25c8c08d17210e0626e838095c713bc27d8a4490eb21d41ad4adb95b60f42502c1ff0bc2113a4f5c9eb140a2b8c2f54b6d857e0aca3dac7c105b61ed2570c69d0d36264a2ebc5d710f52a3624a8a79882e3752538c45f0f9d14361a188150a19240e1f384ff099d0f362788a8b1205033e06780d30799265651d84590ae61b3a205ca3908d212920feca330ba626640fe43c78816102430b87af078d00264ca8008927b24d44b74009927a00221dbc26b076d12b61e28a3a876f12b41db4843858a210a0d6ca31029a07740d648d383962b82030c8d300c228c2491c923147505ce0b9816b0ea905d608d811702e91eee10285cd0f7514ce2b9853285a30b4463680bd045e311c6228a8d18dd292635b8b6c82b7056c519478d8a121e3249dc93b046d27c600889f0947f03f452448f591ea28e2504ca1311990e0e39d838292bf257c51c40e588ea039227bc4f7141106460c88a38923f003c48f446b88d6244a19ac6bb0669286e0448a1a914b22c445248cb919628e24c5c3b314f117d64c585f490db117443648a18eee29c23b6c8a10ed918d61a9863491db040c476485b90b628fa502ca0514752eb600e801903d5121e011801f03d5029624380a5035d01061c480410be52a1651c84a5150a1832445c88b14752eae26d88ee91170fc411e4283911628ea123c2830526091a570cae116290a8643182a0975323dc25245838b0628ea5d3ca2d10ae2e1a251c5490622128a573ce431cf2))) (q (ReplayFast.packedGroup 6 0xafc04f8b87142235bc0b58d59013a31145e08029152e28cc57f85e318b2048c31e8b99008e2f4411b8d611aee26946df84eb1926166c05e8787108e326c17b8b3716ba131c36186c505fe1c3c5ac8de10bea1abc2f28937125224942d88ad71c9e0a542268e2f1c3e133473c8459168a096c3f64317856a066c06b8e790b06274470f8a63085613344c8864d139a38ba02fca3714321524042808d0b92158c47b824901aa0ad413285e90bae0b642548ad709da017c0f188850632239206bc4590ab22bd204fc34b113628b457f8029057e2a5c509800501ae027c31e85b081af28b401482bf152e28cc34d834b145a0afc0148a9714662bfc44d89170f120c8c15a819b033a18f450985b101ae2e6400286b10f5a181c51440d79426226c4678b43122e26cc1a183350d2e054c12080810bc207fc3cc830b0972120c06b895082d728b41a58a131136245c3c48b430d0a2bfc01482bf152e28cc04e87b50692136c18f8433000a0c8c18b809f056a066c0ce85d70c7a245c44d8a13119a2544417882d1052130c5a285831026054c1b286031366218c2fe85fb02d615b2219c3490696284c44d89170f122d0c5168aff0bea00a415f8a9714661ac431e87b3142219542f28b990d5e209c416892908660a5428784c9023211642b38957091510ce51682bf170e00e434287b5063e136c1a48a97056a066c2818a2d00720d2456b84db086610ec53885e103fe23bc19384ff15be07ca281c367174e0c3c4aa409f9136245c3c48a330d62284c3e08295099218f42ee85030e7626ca023c09f05ae011a538ca2d057e02040758249005a2a9c4d1479b89fe23ba04ec029145a0afc54b834b15fe284c0c48843013a28dc3e0889b0c7a16c431e8843146e226c5388a330d62284c48b87890bea17945528b431252159c46a879b166618aa57fca1314622d240c48843006628dc44d89170f1218ac5a188d4813b062415e82b4810b02741d5808495c715343458b5f038d2b7e02b82d2837306fc0dc8628858f0b1c3ca82aa8e7728cc35881090d2e0cd439d86470d8e2aba0aec15d09352b5e0ce803095971bbc26348ff88a213d41a48baa81d728b415f80ea902f117c4af41cb83962c7c40b894305ed1e7e47f82bf0f3d02460488a3292af28cc38289570c5d2b0635081eb161d2afe59b8a9511e222fe2758a9a8bdb2c7c45a8224882b0c1445f4091882a104404844138826122c2f649eb961e22d42d7495b946a0c8c4f5495792ae256c323487594660b6c43a4a5980ae0f9a35eca330d7a29622b2c32d088a15921d0c39d074209a2438c6ef10e10e76565839c8bb7176c4314565946a17a42b281fe95770bdc5874a9b994e2c3a541c935150508961128b1f102e250c5614a9194f2318c40b8787188e2b0a4ffc59d1622311c2f189ff18891e163618784832f29e40cb496b9b2625aa52ecd9314b91b7e6c986de8e27364452e46d78e261b5a51fc7131af91c3e38786d6923f1c3c6be42f3998e0bca478ccc716050b461688c9e90630b44650400b85a2002a05ec0bd193d1eee05e8ca08b5b02f4005406180c216b22d7c0610b5d16760308c9c8397072c2ce459b8396166a112c2250b3903ce26f84ff0c1903b607680f28f4703ec4184321864228ea315c8f114710e8e084862a87170e2c1d14793972628e2045c08b0f751abe35887a30f261e421bec6af06f91dae5a68a3883cf0b1c0f34347868e2eca0adc3a902b51b7636e8a38895f2e8c51643b78a820eda231c463089d0d2e2578a3a83b30d2c0ec457b8af628ea062c3ab018919f639b8a3e82fb05f433e473d952228ea399c60f0e661daa27bc4f71471063e0c7891e843b28dc54f821d0e7a08123c2c6c50f091eae16087aa8f0b1e1411d4a79844a166a53acca70b6e16524fbc61513ee29aa390c721020a1adc3438a3e8d77284c2d5c7950e4216ac31e46038c0628c225ec7ad097907f651986bb14661ecc0fe4a57857a0aaa33ec1610cf9292651c8531149114ee29d8b5681cf28b421c80e68c4728d41f28a47131e188a395c72b146929465288a3694a71f7c3b14a5188222632524cae310ca1342420ca31094619140ff483f908220fc18e89389453218c3924a238902029250ac6a9144528160c68a048f332924240c0d1090119263cc86488f6b008400c82bf04d2021c12447298e5228ca2ccc5d10f6a28b405d8598942318f4509893c8a5324c4294469f946e0ea434f468f94661dcc34787550c29225e6d68a370d5229e23c4c789112d21ce05d887294031c843d7860493ff07945194711968e1c4458e49a98ae626a24f8c08d14e927ae51a8399071127864f089df943a28ea4eeca13142a235c51c49c3947215cc5d446a3963a2b5c4fc86a2933f1a844c9cbad0e3a2c1a49dca37086a2e92270ca39033a1382491c6370c1e1982482c9f71535180e56f860286ff28d41a0835b1332172c1bf449d926a1272192c4650ae60c92478c5e10f99234e51d836d15fe27fa463c54d0a6e2e3444fc3431475158e0468562913b0bbc2bb82e686fb1a541be48999b9e23c46e8432587520c9243aca3300a2264a438cd6f146a1b5c36d8aed0e1d011e0898047021d216e0ff85e9006627c241ac39915951f561e2823c8be728d419385f28f57062415545f386a217ca3c3ca3318b2178c3494785908e) (q (ReplayFast.packedGroup 6 0x371c6ec89f51336105471b84950dfa15e402a8b1d1c8e35dc71f8e4115f216146b084b300fe200442d86f10196083c2dd412d946a205449a877d0bea0d04488812d06b6173c46345bb8b76022a303c1550cbe22e2301c6010e5a234c300889b142628e42b988330c0e180444d8a130c7a16c43014607946204ec51a87ee8c0728e42b9886a8c03265451c45fd8ec618022fdcde11cf228dc20b8dad0c7a284c39685830bca275c4e9893712522c344928a670dee371c6ec89f5133638dc7238e4f00a917d648e83ea8bdb356451a8d6d0b52223a2ebc4ff09fa29820f6ca3703da2154096405f80be1a82260cd610925127e38c871d0981053649489151211011e6df80468197311c62d8a3103ca127c4f381230eea053406589c88b3f1da43ad40478e82371c389804714b915a62b488990b3d169e58d82f08b3f1c242d344279b9e374400c84d3084d15966b68a3515a2130a299c2170fc914ae657859d09162c42294cd631aee1c42281ccbd0ee632ea275c02300420222269c10b021a2932266c11b023a293200cc01900360222261c5a914cd130652f81ea861328dc6d68417061112de3bd861c8917121c5964449912214a2219c37316a901be5188c450e3201ba215ca13078a241a094c9ed0251102602b869d0dd60752200cb3703e50e763518db286f7318c2f641d180ae1a7437581d086cf2c7452e431795a2088202ccd6100b10b864bf862c85672c4459b4059947e0162157ca3908b2257a145c95f146909be48e890e831b28c40ff818d0c8909a644d89ce84871f8c3fb42379bc227d2110ca67118625aa100c9910c8d07ce2758a9483c3324c55f40ab815612520efc31b06cd06ce516811116cd06be22f8824835b16d46df8dc28353023440641859472004c00781850c5505ae51884dd0359059651a84f50ac9057e53a8c93108d055e6b0891e8243100c5598408823f0ea429940df8dfe28c206ecd630b3d035e195833c816b137417040ad8a6e14ba055ca15112d027e1d58a92813b0acc54582ae80a728c426e8052812f13d44774089823e2792042c1cb0f0e311a03bc5e300df2b0c587406798b22a4202fc373161d0166533896b008f27e46bb4025808e15cc0128a3716a215dc51d89170f12160c4ea89d100be28b402385770ae628ec0128a3716a22df448b878916860a2c54584dd02a2250402c81e100a6271401b87b30d6206cc31e8655053e08042f286d306660cd432b87a30a1101660238573004a28dc5a8857716fa28ec48b878916861a2c2c1856f0ae209a4191883500b2130426289510c79017e518813b14661ac448b87890c7a17943578929126e291c4c8869b02ad01660a884dd15c6204a012c0470ae628ec39a805f008e130425b80250ae60a2c545856f0ae215dc014806700ee28ec27e8a3300ce050c00989c10f6613b427a8aad09fe18f43db8a31028e113c02981af03521a740f186bd0de206c45168b990bca29f41ef89350632081c04b809d0e3602b40908a4500de154c2588ae900b101de2958a2c80cf021443d405f804a18f4023857314760a2c545856f0ae215dc01489c100be019c5cc85e5125224dc03b809f041e28b4295872d0362160c04480470ae628ec14580290aee009404f8a2d0a561cb431e87b710da28ca044c9d71462220426e8489028e113c3ae803f0a4628cc0d780a507be1a7448380970112037407380ad024229142a984b10802224c4f682571296112404589910c1e2014535409f8bae28b203bc0850bc1019e03380850bc1019e45788b11432021430d81ff0de228cc54f820f0a1228c426e8489028e28cc0d487a709a6088202fc0470ae628ec0128a8b0ade15c42bb8029064618f450c8549010a186c0ff85e11466052402f8355102a206440d852307f21bc426e84d7126628c41ce87b716f2090a02fc549063218f44668a2d0f9625d44594025945a011c02f802906a62b5c145854900ee019c19180050c7a15cc51d8a8b0ade15c42bb85630f961914046824904ca009419183530c7a13f409d804f14a222ac488402594661ecc35880ab00ae0134012833310c62e645d8809f011a13b444280e2813f027c49940ab86a615bc2b885771732179449a88ab03e613b41ce409f92b60e7202fc20b008e15cc51d829b151615dc396805f0b06027c51680470ae628ec54581650c89027e51984fd009e08ac34e89ed0f5e08f4399860f0e8e1d7a04ec08901be02d4055826f110901be04b805709fe0dec55e85530d36077a02fc0470ae628ec50c829b151615dc516820b11620d0c1e2800f001a00a402f820b078a22bc458872d0c7a0594557833514621e040a984dd11d5017e51984fd009e216c115806f1461011e023834b0052017c04e801308ba066c0af8a330d7618ac518409d86961cb406b88d3146e021443d405f808e0d2c014809d00be28b204ec19d0c8a28b202fc011001a1e7c5198164808f00a451682bf00be324c5e0859b017a00a451682bf152e0d2c57f8787108e1b0c36284eb193628cc2f18c59013a311417b8b3716ba0bfc35887b51426378444d89170f1217d45a18e4f0d0a047c0b58d590e1e027c5c381230c7a1ecc4d28a11053e16c42f28b990d5e36fc6b78ad7125224dc02384c7124a2f445ac82371ac235dc18b8a2d0f6a0d2c509889b122e1e245a18685023e) (ReplayFast.packedGroup 6 0x4f46ac83ff0252011405b89170ed6116402a8c451bc2147c41984df09b2269c3e082db05ba0b345e88b23044a1eec53a86ef0e1e01c44f6872711362764403821b137e181432a857d149a28346b784c716b2011c48b87e710161f84422838502b60da40ed404796622ddc001882b102204fc119814102b2221c70f87e311ba152c3ad864918b6185c30a869d0d3208b44928ac31b7e299410c8b110dc6111c385839f1ac235dc58e804713ea118c06383a90a6e0494442808d07ad031e6d58db31b86246c711848910c221247218e331c5e155c1968a5b0806106c2504071932a28e2022c009147215cc022846d08de158415f8650808b002451c81950ae6269c0948a39032a15cc28f82cd05ba28dc1d480550a6e0284298854503b222140928665087a11f41e880830fd6063c30f8b9b018e07040da804500e1076651b83a9147215cc0ca80550a6e028431f4129947215cc22c8833001228e40ca8573134e1f0409e8129146a2a241b08727100e181449a891703b10d864ca8a3883b30a944044129946a002451c8a890ae606541b08815126a0a944d387c103b21c9c2ae812883b328e42b981d88abb13fc2544361946a002451c8a890ae606541aa89a70f8215744f68727100e1814272893516820d6c4c785cf001228e40ca8573134e1f041b0821b15121c9c4f682cd05ba28dc1d484590a6e0284298805514920494442863f042a110418e8805011e1d6c45286990d05157651c857303b1151651c8459149107660ec846d08de15842a241d9946e0ea42ae8a38827b002451c8573027a07641a487c50ab602fc470413d947215cc3c18009147216640ca8573134e1f0454487270c0a201c51a893506aa2aac22c813d168116664ca8a38850318dc140457986a627ca2aac93111221fca2a2c00911c1149616d80948a270dcc34943d3946e049444283d2876302ec1d844ef845e29e4622851317a113a627481ca885f1ea43df8a4686db21f42f24287850e17ba157c5d91005032e6d68a3712362dc46e78dd110a61a9c2178ac103f1002600484ef112224c40658a350cd60db451c84ef019628d409d8a31001224c4448866b055d0db61b6845f11e9032e00484ef102a032a291c53712a5143650b87cc89df13bc00488a714262dca285c2330c6513be51d8a3908b228dc29b83a9147615cc29244e9916a1a4a1e0cdc309a62c220cbc225116a065a1dfc3c1077e1c32260c38105dd125637d8463085238ba22bce2308ad04b66ac812c89271c547224305860a1be2244c3051c71118e4cd86f888af266c71c44499b92376a20acdc70dd9104e6e38dda87cb16b436443c78d861b221d1c5ad0d89002e00586c4874339e435543839cf21ad21c0ce790d590de673d86aa86ef39ec35642ed811e0bb21baca1314750d7e359859881df2b6c51b40ed81de03b2152c2a5146906060c08380835f11640d741a9835228da18bc8350741041e08383a2814315bc05042ff86a62b5a0efc8ff147101860ef806085d3115c48941838306118a0ecc00d03b1094e082867c83db0c5c2b241df839616720e8c07f03fd065e0cb8b1e8363125c372417d89d2077a0aacd59098104b66b084931b65032e48b84488013032c0968a3713b2002422f889b129104b6065812d0e42002451c84590f2a117c5098893116222bc497879d13d104b65188a2d0582032c396812d11a6284c51c800908be06545c689ed0a9a290c5288029157205ac5ad885103c60f5423982e90bc201fa096c00908b228e2065ca390012116451d405589ae13bc26840098c7a180451c8055004a28d400480cb106624d450982d50e5a25bc51b89a902aa086c03687ef0efa053428688af025a0f120aac055019600a43fd8a308197032c3008a3900aa009451a80090ae624d450982d50e5a086c40a85e500da05343be88af078a0d0c096c7bd0d0e0e0c1af87a50c460f942098aef12ba0d6c4c4862f0e3e0742065ca2d00aa28e430085730e5a234c51b807d032a28c42448840814313642a284370585015631e80550c0228e40658833142628b439089ed0f2a180c51b872d005206543d785d704a6134435c84d909ae0f1421581b101420ea4297888d0aaa0b3409289788143160c11e80a11149032e51c860100aa15cc2bb872113da1e5439687af04a61ae41e2823d127e1ccc050c60f0e8e152a04ac44500a2025202ac60113da28e45188055032a137439685d709a1015651c8195145a28c41608b5b02d61804509863d0c0628dc39687af1402201c0968a390c021cb44f685d70f5e15cc0ca8a2d14620b045ad816b142613743018a370052387c50c85231782232c4af8d5906a60154717817d10b6027c333807f0c2e258c05040559bc228dc20b8dbf1b5a311c11781cb0f7629d465385b70b5a1b2451c819502d61cb43d78807165a284c02a8a39143227b414d819502d628c41608b5b03c618f426e8029018a18d40aa844500a216443038a05012a051c48887710a1501565e8859d195e2d7417f870f092e1b8c1cf83530ae628c47278a19140229344f68055143a0eac3f78a051ade1a74263875b0ec217ea02ac35313da0a6c0ca816b146e28c41608b5b03c6284c6df81ed00aa35bc1bb837506f22b841e34055915e22c451b8a190ae639e414d819514620b045ad8a13082e36b401484c714ce))))) (q (q (q (ReplayFast.packedGroup 6 0x57c377870f1b7e28ec39384930aca36b43d0839f146227b410f8a390b52205430e8bc118b60bdc2958a9502ae130c2a789f5060a246c6e18b0910b235b450c848a8b7f28d450c848a8b3f123430344939ab2329c3168bd114f216dc1f2800919a20ffc62282250f76057c377870f1bc2105c6df80451c3e28ec4f68727043e2bf42498045147627b451c8a190915124e51a8d6d0c5e24d42d484c718b616b45e08ac3073e14ac54a885906ce153c4fa84931236370c5848dad0b0b276448b876d016e0d644a68a648a572f44112852a87c328c451d8727097e2a7c3dc8b8f0d360d0c46e87df171a1cfc3a18a2b0b7e0f82245c04514761c9c51c819500120afc0468549056228843e0845d02921fb4125869d0b3d10a65e88b0f091603da065c493146a16a46d68b0b01950c1651c85fb08ae38bc21483048acb28ec44d8b7a8a2728e42c2864c899b31141178a310aca299c54a84eb099a144c3ed464d9c3e034a324c5e9102d18be4f68a351332087c5438b348c5b02ec16d8a39001206545b6461f8aee28ec4f68727047a24fc452860f0e8e29aa303ca3b153e181a2f7c5bf0bdd18764cc848d043e2a7c25f85d302160d0410287f50c61181e25f85288b43200c2d04605953e0812301c87d0939121618e84848a2f05541cf8b090a2e034a260c2bd031225da231c8f70555034e54e846301a50e0e20b8dbf06ce153c4fa858f1612130209fc457027e0e0a164c2c91502017e27584cd0b72017a2ebcb090b721a822ddc39f0b75168637b85a0861b125c6e18803073e246c186849388ae124a2ddc6f70a9e16861d089f50b422272260cdc31236180450585fa860b0c14069c5c70bae034a249c601098210a471743838b761bec1c1849305cd17ee59586fb074217ec17344c1860a1302300cb2b0df60e8417785fb8702176c70f884e8b4317ec1c044c18742171c26044938702168470f84928bfb2a544c981f28bf72a742e3400b85a2002a2efc37b106107ce15981f3153623c22dcc4eb00322b72282cdbf082e14141ca85ac8a0b28d42d485ac827f38bc2dc8429027d11862828a32873b03741ce434788c20ecc1a345b38b3229dc2d940cf9ada033a2bfc77f130218722aac4291c5e213a274c57f1592177a0aac4170b310476649815500c1046e2a789f48217042c08d4115822a04742aa4105947603f408240858b3613a4042437b80ce29e41bd43839c920e0a2edce4916d1168672485a08baf391c1c145c79c8e2da22ddce251c6516e6711871686f3393c1bc43a19c9e0e8220acb59082916ce36f8414892f125c20a45ad96b21b8a2cecb590dc9166636f86e48afb1a8c52e45698d4636d20b0cb1d1b6905560b081548803100451c41e182c207820d5c1ab1471015602a8a3881ef27ac36c40ed81ee03b22aec68d145905860b089fe88d316cc1168b06832f1c0438285da82c3065c042414588d205840a2454b8aee152a2a7cdbf082e200a0f0c1e103ca0182184cdbf0611152e22887ce8a531f5451d44ef92362dfc277411b82361c9c294412192e20482235c46b0f25151616e8b62843f1c9c4f6821f100d14c61218a4e8a531a6c3dc85fc8a2f127c4fa44ed89da135c477450182b235ba277c6a91519127e20b859689371dcc426448f8c2e1d52229c42308a5097617c825c87fb324c6228ca70b5e28c44cf83fc800f12ec00389248913052430f4181830228e222ac32d0aae126a030cc93188a072c64d8a3100c20bc422a447f809e2d92237ca0b0dba065451c4455952a108c6498abf152a114e41c849e885f35846d98b4b164910860278ae087af28e427e819507ad107e6e1841b80322c22205ccbb197a16cc42e8779045902ce0598206855f0abc4fa440380c6081a1dbc41f076d0416082873704790e3618b838c880323dc1ebc5e909510e1651987b90d360f9c2e3854e83ef162443d416f8c16114a068c45508fe25b205ac459146202d40fb80d109ba054429c8189057a05ba1b4c2ff040d0d8652a8343034508e618e823885cb324c35284eb0032022456e82e485e7299c11084eb00322b7454a41db98b2076c51942e593ce0972148ca330a5a15a414842a7882e0a9c51b42c99926214c2108ac1054f140c4d0894684d32d7445f82f283b728c462285e31575033e0678db283b328cc4cc869b07cd07065198999012506ae0cd840a831f1f04225418394661a442dc417f940e2834523413f9c8e04fa0aac15502fe100444a806082ff07cc0aa415994661a6c4cc85d30f720f9a0aacca7195e2a541648abe810b166c04241419b06361426984cd0de622242178b30827f118c573413d93b21c9c4f6826882530c6445941258c2e289a069c3811139033e2948154818f1404273874b03fe1d643ab804f0dd101c60cc8208808b011422c8a38808b01142b98a38808b20cc0228a31154a01c4004804514621b3c44d891702fe28d418082e4815b205451a407180e200240228a3102fe28e42b9846d08de24aa038c0710ae628e2038c071146e0ea40564071808a28c400480cf018e05fc28b89a7146e0ea451882c102fe2d6c03883110ac2063c0c18b9b036a034c0d5407196b628dc1d480711461033e1538a36818f00240228a3105821942038c0cf091e1a7a023c7b90cc1011600484ef19a228e472781950ae62a2465385b707ca) (q (ReplayFast.packedGroup 6 0x11451d872700d228dc4ec8a39032a002444d891713da160c5c68a0f140e28344ee845f12962534419887d0282127451880b7146a0d0c28f87c506a216f426f87d9134e288411987c110be1fb20d6c641173906062cb81ad089105ae7178a39093214b42d0414588be2e320a0c7cf10fa127451a412b8c8225a208dc08d0c7e150c1e9406f97a23114561806f0851031e6df8a390f4201642dd40a791362c4a048ca3b0aca1cc45c1406b9476269431d8a3b114e269431b832080d3011451d872700d20b5451c81950012029c2bb856500d628d4436865d0c8215842fa8311116501ae51c80a70ae201a4063886d008a28ec4588a1d147213f4034806b00fa028416a81950bd221ec105804f10f20f141a18a3106fa08ac048825f04c61012063ca39008a28ec053857713da01a439e8105129621f42f28937125221b40228a3b13da28e42bb873d08be1c9c49f89d313ae286427e806900fa06542f4887b0ac21924477820b009e27cc51884df0686187c0e9803f114a12443a6874f0bf1029e0348a3900121ffa03fca350216266459a406b80d2011451c800900d615dc3ff406980d201140358045147601a445389ed00fe28d449887f9120a20543938a39032a00242bb8a07141a269c1528a350ff218543e08a2716621d843b388e70c4501fe0348045147627b451c819509fa01ac2bb84a906a2122a035ca3b114e15ec082894b14d101a60228a3b0e4e28e40c085770aca13540228a3b0e4e28e40c08577194e18b45e885b70012334405382c103ca031c046854902a2092c3b4812518b601ac54a8b01025601140348a35014e01fc7178a390302378470f841714761c9c2bb85651b5a36fc6ac8ca70c5a2f4453c85b707ca002466883ff03ca031c3dd815f0dde1c3c3d0839f09ba0b040ca8151138a35bc263821f17d22f9c0ba8677149a046c289412b97820c0a035c04500d228d4053807f1c5e28e40c08de11c3e105c51d87270aee15946d68dbf1ab2329c3168bd114f216dc1f2800919a20ffc0f280c70f76057c377870f0f420e7c6b784c7043e065442c806b0706086c0b58b4a8237299c08d407f94721374160819502a2271450c854909ee051446083530ac217a404f807e818f28ec3938bd114f21a4c1128c5b0b3e311a053c0691ade329c3168bd114f216dc1f2800919a235641ff804514761c9c51c81810aee15946d68de1082e36fc70f821f1462311410d82250f76057c377870f0f420e7c0358a9500f6316c5618bc10a5501ee51d87270b3d01ae51d87270aca36b420b8dbf1c3e27b410f805910b2153c4fa83051236370c584801909a60504526851313a61d940f48e2e80d3329c3168bd114f216dc1f2800919a235641ff804514761c9c51c81810aee15946d68de1082e36fc70f8195126a16a440a8bc1018e0b040f284dd06b228e402280c709ba079416081810c5a28ec5e08935194e2f4453c85b707ca00246688d5907fe1c9c2bb85651b5a37842b884171b7e028470f821f032a13f40348a39018e13741608181032a13dc22883530a9205140a881c700d613144e5406b8bd2027c4e28b2080d338bc046854902a2092c4e28769024a316c2ef837b14ea1bbc38787a1073e01a459681dd00f609dc05381d502560dc428a406986062c0454a81570986153c4fa80d31c7e39042558af9096201ac0348273110a0f441ab864112210d666b6862f054a1b6c62d87a10bbe0dec1cf8a750dde17b42a789f5060a246c6e18b0910b22a5458083030a9205444f389c5118238bc28941258f722372063ca39030218b40228a3b178220546538bd114f216dc1f2800919a235641ff87270aee15946d68de10ae2105c6df80a11c3e087c5188c450c3a089462d87bb02be2b0c377852b0e1e2a543d0815709860e7c2a789f5060a246c6e1839d086624d451c81810aee011451d8815120227b4393821f06b218b465380451476087c51c818117822f4462288151462187462d8ac3001233442db852b152a356439385770aca36b46df84171bc2387c53c83e507fe08943dd815f0dde1c3c3d0839f02ae130c2a789f5060a246c6e185a9161221646b6893513da031c4d8894b129a0db2063c74b14722864273856108a2152404684fd102a011451d8727032a0024521873d018e15840ca85e90249031e5b78493001a013c30c80c7007e2b3c272883e86b30d640f4834312c225943b285cf0b0910ce71780d31c7e390425584b30962261409584328b0b0d0431844938ac207fc092cb6d024a089a0c0c045147206540c086dd146a28ec26a889b0b09060651c8045147627b42df80450926060471781e51bc2329c3168bd114f216dc1f2800919a235641ff84171b7e387c51d8727147224d42d48815178216b451c8195001228640c2892a8b5b35b431782a50db6316c2ef837b14ea1bbc26385ad073e17ec6f08e1f194e29e42db83e51ab20ffc2d48d6d0db636fc20b8a3b0c5e316c2ef8a750dde131c2d6839f06f62f0451c8afd140e28342c28dad0bda0e0c2a7885913ea2a540698b011c7e39044be8303130619e22fdc5651b5a17b41c1854f10b227d454a80d3160212640ba83028b7f28d450c848a8b0b24d451d89ed0e4e1612249c045147627b451c85bf1bc2011470f84171ab2329c3168bd114f216dc1f2800919a20ffc62282250f76) (ReplayFast.packedGroup 6 0x28cc3dc8a350ba607620a0c573151e026c47b40779462311403b413d9332101c3cd4113932a28e2061c3b50cd100e6089803880a736fc6d58a371006104c20f85d8807300e41c98a2e808f030c09e8053146e226c0238b7d0282050c06180091466011c2d54143954a28c20a0c0c3027a014c51b889b122e011c51a863d057104f64ca8a388187014c51b80c3008e28ec3938564820f0a0426982768187030c51c40d99b56016442c80cd9b5628dc4018413078214b2061c99500a628dc0238009146604f44a580cd132a011c0298a37113615cc48b82c10312095406182aa819b28c40f4407f958607ca035c4dd02a2288c0e3405380a6011c0358a391352014c0048a3312cd01ee50c816480a7011c004807b00a601fc51c8025146628d44cc88150c7a174c0fe83eb0efa18840838837011501fe51d89a91471014e0a08a3b00a601fc51c40539472050451d807b00fa00245198a1911ee014c107848d1081014e0668047028228ec0e68141147201ec06c81d5034a0b0403e8a1911ee28ec50e83c5041621ec2f08a05028e050c02981e3035d07364f6873c834b28e451d800914662a7c1e2861e81b303340a08a3b008e00245198a31153e0f144f6873c819b28e40048a33034a2a7c51882c100f601f450c88f7041621ec0a3805308be050c0f184dd07be220422781411476252c43e8047035e27841df8b9904c6096c13082510722036406641af80f6098c1308404834b050451d83c5028200245198a3900f6187c0ee414180f626a451c40c79c5e031a03dc1410e4e01ec1608009146604943b48151139105064ca8a3880f700245198a31147205042b9804700f5058e47b82aa828305040048a331462123439380470c0e05040048a31075214dc19e80b993da28cc34d848d0e4e086c54f8093078a0d0c1c28997017105064ca8a38826f24d40e6412194161e2c34040938f720c4a023ca0b0282011c09b8141008e04840494137946206bc51c4121801228cc1194093932a28e2023ca391416087c0a08137008e284c4ca40478282011c4ca8a0d140e2bf40048a330126282c10f8141008e265457e8009146612341468a3503aa28344dd89bd136e26a44ca8459001228cc246869113b2245c51a8243017e19040608a73050e26a40048a33088e24a4139818b134e147c26b84d9024213d4235879308ee058a090c6ff0d121a442bf812106ba26444bd897282430b2c16c8559107a14e419584890292093412c824b011e189c3a8841d034a0482143c90d16c20d542ff8535063a262c4e389c30f92261c29c828684871164004824303160afc1554093812620640f4409394662a7c4ec891701262e3209bca31026e284c4ca4137922e1eac0ea8a35102a04da140c5b31b7e09dc0348019055d024e51986ff0d121a442bf848d12960d0c43e8281121a195c32d8929012626444a784b7148d0a3648b876d0c050a1e0a4848282c7058c22a427394661bfc34486910afe0a34274899106b9090e519828d058e06740cd8539168906be1218189125a1e2c0d7850d1469090e3d581d5075908ce2468891122e29b4119848d1122245c536861104862e3a119c7310a61011e0238a38826f02fc06083010bc2226c4f0832e808f04dc40a8577043e05040048a33008e002409b8158808f28c44cc804715aa00945048b3f114628ea023c99903aa1eac05d8641008e182459a41378282002410f8577146628d401281d5146226544ec8afd0e4e27b44908273021604da0eec2bf004a286403e88f7134e288422e81dc826f276451981e9129604dc14384df046504de48b88190fc604da143ca3303d21ee440c87e10e060822139c9d9001228cc4d48b8d129607a210fca390aee050410f899504e509de6df8367082a01a44fa854f082636ac5854273801228cc4ec862f028b2a940a287ce84bf05a42e58808843f00245198141146226545038a0d043d08ce0c5851e843f12343938917016e04945c785090fc6142a0f4c0b7171d050651c8a370282087c0f4807e843f26a451d41839b7e105c582407f8012087c5188189146a28cc2e989990f7201fc0c18574843f056451a41e9828228dc0f485770282284c51b8a1900fa23dc10f845d134e0afc0ee421f946e286403e88f70ac20afc15541e9935228ea0eec489029209344e441d5858206243e781850556116c2b041d3924a085425d4141932a05040048a330c5d070e62c8a33146231142f182f7161d05060a089b7137628345038afd0aee00245528a31146e056c05cca3306fa1c9c10f84bf021604941c280b9171e14243b087670466264437086e70fbe291c10486750bdd05060e98a0d140e2bf42bb81410385074e0048a330c5d070e3938009146604940e187cf0e9605120e1c727146604941198767021612fc3dc89ed146212345c7850912961f7c1f080b9070a218c5988ac713121b9c14341418012152c5198a31146e28640a088f7041a070c51b8a1911ee08340c5854b14622bf400489ab0171070e5c6894b171d0506004854b146613d42288afd0aee1134268835509be0f8205cca33091a142439387b9171e04943818a52812327d4034ca39073e034a022c5650e5e0242004c045147601a451b889b02821c9c4ec8a39032a002426d814513da2e342b28a0f0a1e02e41a689a71442070c3f64141857e))) (q (ReplayFast.packedGroup 6 0x28d210cc355014d03c64f081950ae609a422c82190ae6065409d8a3500522e7c446835501e108664d381bb0b621f1a078c1bb094902460788219012215cc22c8833014d086651d845913f9024604881b79136029c40c85e5020a21f2048c21912320a3c44d8ad30caa02444f681b70b82233c1f84219851e226c078824b18da31bc0f28a3103de07d45d682d7043224d45698a350b62088c3e2856f0ae2291416381eb06e6021c4f688f30baa29fc17042d783ca28c40b141af93da06ba163ca3506460e5c2a8428f83ca28c44ea89d102c731bc6368937171103c607881e5146204ec2a689951136058c32088e10ae61ff431b863b0685058e0ca84fd132a226c2d881630a9a160c39b8739136503c651a80f1142214e451d40f1946a153429c8a3b113603c431b863b06861ff2078c195126a03c41aa8c6d0a9a0a3c2b98b5302c50b0639a89ed0b810a3e44d881d103e0fc42c1422388be1ff20c8c4fd032a15cc0c884a508da2882108c2bf076106be1f885c082c715cc28c84a481c710f41b540cb84b22382048ca3b13da1712013cdbf146e105c6d680e31ada28d42d4800909aa35644a18c9300160b444ca8bad011a121c15f80d50a92078c01383d5074e0eac0c685e31466079462281cb108e1b5436d87a105ee1c744f0869f1bc202445058a1313ba334465386ef160e1f6c26384cd0bfa153c70f885913ea0e7c06540e380120afc51b808d01aa15245d6848703c6009c1ea83a7075606342f18a33018e282c1eb40c7975a28dc243854903c60f544f0869f0121009e51b8009011a135415f80d5063a0c4418c856103d608440e8819d0c8a031c38c8a3700120afc04680d506220c640f581d10422158418e8bad090e13542a481e3102a0d043a48633123a25e407380e313c20ea41fb8027012211cc5058b96818f0b041634091947628e41118ca71c3e002426a8d59057e28dc04680d5082e250c64982d100162eb46d68de101220c7418883190ac207ac56e82110b2a1b540e8819d0c8a1c742f18719093228cc0f28c45058e0b0440a81cb05ee0d0431987490fb606bc48e870f095e2f040718429004e20041d780c6812328ec51c822313da329c70f800909aa356415f8a37011a03540508549175a121c0f1894319260b440058c6f18da36b46f083cb07aa10c41d5809f02c6082c38e85e30e322c1c519859503ca07bc36a8c4510aa0d5440c881507e228d46b78a4316960f5c02786db0ae212ec04282f70fb606bc2638a67012238bc14783430c6e2e62163c47313e10b060ce86450e32178c5198a3509fa0d4c02789a30a7e0afc1608b6f15e61d22160ca35033a19142f18719146613f402789f316de268c01f8ab683a3158404f81d08447002415f8a370a922eb41608b87146a1f2c18c881504450b0600482bf011a035450c856100fa00940c686f50bc628ca157c18b0d620aaa130cc9304c10a96505828d88b621aa143c8f1152a07342d74283802a2882140c6410c7a0aaa13ac6410f1e0aaa0c7c26904aa063c43e42738f821ebc4d342698c8218f4470408b8fae022a131c15313390986584805f008d05e600488d513b5037e0bc8333150a037a074c2b3035d038635880b5147102a605480e101d2291212cca3b13da0a0a12ac6410c7a0272048cdbf0a9e105c3d0809084a32a640a1424d945a023400482bf0a920262125c009145909165168009011a0afc2a480988487099c122423f928a07fa119c7d3073209d2062c0bb018901fe1128a3318b2178c03f42238caa029c21c88b28297215c4f78206814728c40a581890a9215d4051823e843f284c31e83ea84370afc40a80a70fd207f640a889b122e0c020f4c8150fde18f450e85f501dd07765058a1310e507565e88c9303e62a5418181cd8a0610620d7cc9316ba114c134417d83961f6c0048c9282cf0f941d185b7192602f20b2c7c10f5a02720b1ca31094606320aac325146d020e5338b090105047e3e082d711b9044e2e385550bb5020e0aa849f010503666b7842e80ef316403b8a328173205448a8926808b153c0224083873e27d437b8a9d06f2020a05bc4ef0305020e2e3837700eb0bbc50582e6808b21646df8044808f23ec1ce8aed161100f62768a38801328e402380091466044c01a8a130b5628c401e8b48808b03640868052806b011c05b8165006a0ea451c8573069210d426d8459068e132c47b811f017e020c11183e30a4500d60238165008a077c03a80b702ca011c0898727006a159426a4075801228c408980b8806b282c51c84db06360d2421a807d1432203c03a803506de1b42062c0c502c5050e51a89351466174c36088e90fe221f40a141658012011451881591469011605b8045008e0c6c21a88b2828b245c24e40458226226c4ec8047016e00240b28aa5028a282c0224165913628d40b28a0b0349059651a803d086a28cc4cc817d146a28e40c4803d058210d41aa816508ba059c07189170601069640a80a682fb28d40be881510ee18820b3c31b09c6020c1e4870d066d05961a6892a816f011c05b8a31058228e40c48072828f36ac5338a370b662c2413b80690b6a0baa0a1ca3506b607040b3410b87660c3c2fb40b7801228cc3dc8a37016e044c393889b13b228e402384db02860d240ef89ed0d36042c49f8921172a04f41b041438012) (q (ReplayFast.packedGroup 6 0x28dc0498935146a06445164093913615cc01a8a2d04d2024c48b890c8127238406080bf0ab620ca038c217110900d600a8a330d3627b401a8739012500d605c8a2d00e2026c0a08573057e0384155819b033a00d405a8a33055e080c00a8a4b01a2040407f81590be628d427f81f701ae0b4c047865301b501c605c8573145a0afc07082ab033a066c1958035016a28cc15780151496034429c89ed097e1c0c0d08a9f0686042c47b887b01ae271c0008a37011e0c740388917037e15b2085c69b13da020433f85d50c2e16941f789b50192126a070c0d1017228b401a80b5057e28cc00a80bb0c82030405f87b9097e068441180d7011e036e51b889b146612fc4f68a9f122e0d0c0dc80710212141c4d7821c80e328cc25f83430f721a6c4f687dd07e20814381816900e1035e29c8241047e054c00087dd04a61812068c5730356056c51b40a98a7228dc0468a4106220f3c05480db0351030e09882d2817302e40d581548173035c5098a2d001202d451980e10052030c00a87ad0e6a11644f685730d36162c31e859302d2185c3c880b9146a147c0688015146628b400480e1016a18f439a87ad13da1a6c0b480b9146a035c2b9820b06a613240d18343097d0346068820f03ce28dc4d984be81a3137c519869b065619fc2f4887b138e132451b847b0272191c48b849b0d9a034206bca13145a002405a85391466038401480150f5a1cd44f68573033a066c06b832b0d36162c31e81690c2e1e4433f88f7017228d443d85e9064e28dc44d8b990e4a1b1c25f8335170502e6509873514661eb43c887970d5e1a6c3d88999017213cc0c940c3802a28cc3d6873508b228b44f6857309b606d415f8539018600a40a5855d056a06740cd869b0b1604f419581690a42185c0cf8139107a19fc104805711ee0e2c002810b0ad60cc41f9810e8187062c358807280d728b451882c500d5005651680150ae6030c47b83b3033a1afa00ac0c308b215cc2888a37043628d400a82bf036a06ec51b821b146a003c0128a20837707fc0dd851b004a05244d382470555030e05f80c2837715cc35f40158ae6005400883b30d7d06d60048a2c835706ac0da8815146905be498816e835706d42b983550a7213d427081ab01ad06de50389190ca906d60da8a2d057e226c2b98917014e243413a819b033a11942b98557065620f20daca2d00120afc2b98ad3126a28d448b88cd135e06dc1a88353036906de2ab84f508ca13840d5832b107906d62ab832508ca15cc29c883d154a035c1da8a31041e139c11f8a33011e2a7c45288f8834328d4225825082970a145168009034228dc21a808d172214f414c814b10ae0c520d0c89b052a284c2b9845902322ed20cbc09d134e066c2b04193854228ca0c6c3f91475061e15f846282f3216413041639466237c0cb8201081d02c626e81510902071a057cc930591022e3e087af16d9014e2a7805280cb022c39a84bc804f02bc51985e3145a00240138065142628e405a8a3a80cb02bc51985e3146228b40048027141602c451d853911aa061c5168009015e28cc2f18a3102a20afc29c806503d623546368163034205e41858b38830f295c0608af6816328b40578a330bc628e405880c7146d02c60578a330bc628c40138a390312061c5168a0b0c8a18ac51a81fd147902be5168027141602bc05888e1018202fc2f08a38816302bc0138a131472116451d40af947226540138a13145a009c50582bf032a061c636818d1442064c0dd82ab10660d2c516802714162bf41eb84a5146a02bc058821b0b1a0c020c9ca2d004e282c15f8195056106365168027141631b424481b5134d061e51680271416004c14141638326061c0eb8a3282371fa451d40f183ba28ea013ca2d147200240138a330bc602d40b180271466178c518818900120af40a8864501e2153446a8065023503c60788a3b014e28ec40c881b035d05de70f830482c703c40138a330bc6002444d80b51475046e2f0806a81e328b451b80271466178c0638a3881971a6c3dc86090ea9031e046800914620af4251854901aa29ec0c64027804e28e2048c8a71475009e0ca80270496031c0788a2d012228dc04680cb086e10c40fa8c6f18da07bc2b88a450a8607ac13d85d4804f009c1aa8815146a13f42544027812228b40658855132a229c01340c7812228dc51680cb0872092c04682bf074e0eac1dd83b911060d5440a8a3509fa031c23f823e81e3024451b8a2d019610dc0ca8c6d18de07bc0fa80f106aa205451a84fd095228dc2b88319023503c66378c6d145a024451b80cb086e07bc0fa80f10632046a078c2dd145a032c21c8195057e15c40b184fb07d628d42a280f082c7190431e82ac81e3024451680cb10aa28ec45380268197024451b8a2d011a2eb424381e308822eb40488a37145a121c0f180f1013e278404680cb020a082c51b808d175a121c0f180cb147622cc013831d16d629a2094c129146d03c61258091146e28b415f808d01a9032e51b853d07520f42048ca2d03ca28c4636809113c203c40658163147627b43fe893f02ee1ce45c1416383ca28c4636809101e228ec4ea89d102c606da065cc6d03ca28c404880f113c2086422f80cb018202fc2f0421998da0794518809101e228ec11182190f89088e0f28a31012231b40788a3b034a) (ReplayFast.packedGroup 6 0xb1c17688b70842024a0dfc63d14620af410c82a5060a036c1648917037e117c15c835505150c1651b80c714710c0e0128a38805f28b40ce802e83e328b450582a509e1020e42c8082832707c40c9430183e20cfa045c1f10115026e0f8809a83af07c40eb42f783e20c3205ac1f1016905fe0f8817e82ef07c40bb41af83e206ba032c1f100c908660f8821883ab07c40ea411f83e2047c51d421783e2085a078c1f101e107f60f881fd147506960f881a4828f07c40a3406983e201a209fc1f1027d0bbe0f8860081a707c4069416b83e205aa083c1f1020d09de0f88276814f07c4053412583e2049451d42ed83e214a2082c1f10209080e0f88202840307c410041f583e207d212cc1f104b10bae0f8888a83df07c40f741eb83e207aa0f3c1f103cd07960f881e483bb07c40ee42e783e22c620e4c1f103910b8e0f886f114750b860f887fc823707c408d41c783e2071a0dfc1f1037d06ee0f881ba837307c40dc423d83e208f216bc1f113bd06de0f881b6859b07c40c982190b0d06ae0f881aa859307c42b341a983e206a2163c1f1095906460f8819082bb07c40ae415b83e2056a0c6c1f1031905560f88154829707c40a542c183e2227a0a0c1f1028102460f88090826307c4098410f83e2043a085c1f1021504060f88100857b07c41de40e183e2038206dc1f101b50ad60f885f0856707c42f540d783e2035a068c1f101a10ab60f88afd14750a960f88374844f07c42e040b983e202e20b0c1f1044e28ea05bc6a5016e05846d58a24806700cc51642a189aa28b214fc5b304e902de2b480b685330d441524071992601fc02c807103010a566228c9318b20b4442386ef1b7e01fc5618ad1056614146d5828f85e6125a12ecacb05e507c60f88a3882571944419812a841f324c1b9825c8303060424f8a3680bf324c1b3805f0af903de582811280eb092c649820e808f324c07b807510b2175c023406f994e324c037828c80ff01fc518428d97a21a840e683fc815311442af80a883e7282c46b8a388227387c22b849502260052057cdbf02f221646e18a25015e246c21386a482f3324c0f98178836700fc0d9428581761492066cdbf0a9e0332141c31f04e22a82093c02300361d5409341b1892e29dc0d8427b946e031c51c40b79b8602da13acdad146e105c0d8427398b20b8a107cc451462072c17b820e84d30afc116426198b2009c349408b93be24ec516405d80ba1694045425392ea04a2128ca31031201ca107c7db0bf9020e53380830a2d031615f80c483d302fc33f401380260a0a00ac015041e0e820eac1a503d228ea049c0090125037e06f8a32810b02140ea423f801208fa051c0090145034e0698a38848f0a3451c40a7814e28ea0f0c4e9146501d60f08074848b14e45a18a3a8437117c10d40c7818e28b2116c00901a9088e0048a7a819f00242ea4047808e033a10fc0090f6908760048c930b3602f2074cc9301d10476423878510e101fe622807e80eb316451983030239005600a8074843713fc3064009801228b200ac381002a0dda04dc09b147505fe0bf8a3a835f06bc51d406580ca28ea10cc9ed1475085e10f8a3a8107005404141a5834a28ea107c01506f1080e2158a3a8403284451d41f593d228ea0f8c015132907be19a8a3a83d7094c51d41e78f9628ea0f2c8a5147507763fb8a3a83af1db451d41c9938228ea0e3c8c9147506fe4668a3a837726cc51d41b9934a28ea0dbc8dd147506ae1fd8a3a835312fc51d41938a0e28ea0c8c3f5147505761ee8a3a82b70fc451d4155915e28ea0a5c94b147505064e88a3a826322c451d410f937228ea085c9ad1475040639b8a3a81c31ce451d40db913628ea06bca0d147503465038a3a81730d9451d40b5929a28ea054c4f5065a12840ae409b9472026c0548025146902a631e8a131279026e509801511360b040828735013600542f3894b020a190c09d8a3516ea0ae445e87328137181c5194093841a183c176823e80e32c2442c87291add005600a8a38806b1ebc3078758802b15cc01a8093002a28dc50984591066029a00aca2d013600d4125853d002a024c2b9808d015228d427e8245032a0afc1d48029143e1754446854502a60b3405c80d104a6035c038824b016901c639a87af053e284c31e850713da036c458860f12161d6449b89290ef209fc0388a6281b71e3433d82050a12195c2e187530eb2102413f88a103e2221206bc09300520ea415f8245011a026c29e80ee81a314f404d808d0126091415f83a9005202e401a824b0a7a02342ea8093015228d401480150e6a1ebc50983a9048a18f44f685730a0e034435b879d0d720834458860f0856242c3ac883304fa14742ad887f06d1034612580b48173247407740a981260914046809b0a7a284c15f802903d1026e22c8a2d012600d41258573108628c409d8a35142620cc5cf4093806a092c04d853d0ae628b447080c1017e156c1d4852f011a06544d382bf015200d41258a2d013615cc47080c1017e0afc0498935104628d2054c055014202a411f409b8ae600d41258a2d11c2030405f855b04d200540ca8273057e27b451b889b012624d449b8a3501360d541a485b106a217a40db89af137a23f428f85390f9e12240a4823f14621a74293808f0eb610343bc876f039208b4408409b806a)))) (q (q (ReplayFast.packedGroup 6 0x1ec22283230bd216440268e2f0e560e1c6228c59046608bc16885950d261bbc03a811d098e020a03dca2d146a28dc2c4808d14720afc116807a80db28e42518a3680d33784717806880cb114404b405d89aa28b2023ca2d017615c416f82a8807f011c0048c9318b20b4400a8cd1007e1bbc42380270b361a4a01fc03f01b628dc0638a38807f28b401f80c1017e02ec0238a330f72036c51c8a3702622a7c17181a0807f28b406d8a37012201742a7801519a20024649804718b2002c11d8027194e01b402380db146e024402e854f002a33440048c9318b2002c11d84171b5a36fc01f80db011500fe6ac870f0f4205540238a3302621f7451c803f0122378406d8a37008e28cc4fa858f0226060c004806502aa04c43ee8dad002a33446498ca70d2a026c516804714661a5408080db146e152416b8a51011a28e415f8219004a0bfc3dc82070eb609f450d409b946a04b42cd82610fb607ac4cc88f108c21b2c0e1403f858e00fa036cbd100ce1f6c04d806d04e9026e06d808b145a0024649804717a228cc3dc815502621f746f080db146e02346d68091002a334415f82191ab22a7c0ad82c70a921a543ad8279034201ac03f8842812728b400a8cd10012324c005823b004e01b603086d680d727d42c7811303060564160819901b1019651680db146e00242a4808d057e026202ec0db01160172030cbc101090176516804718b2036c6d6801519a200246498027194e356402c8061145a036c6d68d5900b217b40238009146e023451c801519a2324c15f8ca700ba1f6c47881c30c6a0092030cbd100ce1f6c5e0808480bb28b40238c5901b628dc0468a39057e009c349822f188a18d40124047945a002406d8a37011a0afc2a48099145a002416b80db1276356451b80910a92294451c8195082e36b46df801519a237846498ca70246024c0a88c45045e01ac0b386ef0daa1c3c3d08047145a0b5c06d8091014636fc6d68a37082e329c004809302a2311411781671276356400a8a39032a01ac36a8cd10dde1c3c3d0854914a2048c15f808d045a0194156813102aa378464982191782026c0368bd1143224d42d780610ac219ec02c81010a9e27d42c7805d145a0b5c06d893b102a35640488a370a9229446d6801519a2378418e863310de0be4350839d0306044a02ec3d503c60bfc43d81610d320172036ca2d0126054406d8a370a920b5c5288123013624d40364047946a35bc26380a517a208943ed82f30a9e27d42c78bc105e2011c0c18112814b28b415f808d045a28642b081f7050a0da2051ca2d146e0afc046822d0a92247449c80ef0622158204dca2d1472065400a8210812728b406d8a3700120afc4f8406d945a036c51b80911b5a002416b893b002a3344649859b017a31140e5815f0dde17b42a78dbf082e35b42d48d59194e059c1ff86db0f4237844fa858f102a0ab45e885af05e2011c0c1806d051a1a8462d850310720dfa036c1f90612387c09f406b945a0024649822f017a211c1128bd10421019606d8a37018e28e2031ca2d0d4207345aa405b8d32075c1024053945a0afc0468589062208fa01fca2d020603ec07e85cd0f1a0a2401f8b48809328c40c4806a8063014c08680cc802b0a9400a80db04b200c400a80db016a0a940a58b16806328b40da804902a20b1451c84dd002a036c0188a33054a016c10c82bd04b2164c122845f06c602c40c4809b0149016e1818a34809328c404d80148053151c1614025845a07da00aca2d146e0a9451c8029145a00c4519863d146e0a9451c8009057e2a7c00a891d0bea064c51a818d004a27c40a9803114660a940d481ef05d9005651681c905420a9451b863d011a01242208911126a35bc51a83ab1166356420b8dbf00623164519800919260b4400586b1057e178c6f085491b5a28e44a080d513e202644118c450bd211f423c8473033a08bc70f8e3f099e1e1c27f84f5108e38bc36a81e116961b6c3d0839f0dee00542e38a9d13ea200c53384c704e603a2014ca31031219145168a31058a15240468029014608b411181d510f628d2027c1a90581012651b8ab1146e152451682bf146e023401480ef049900d604c8402806328b40df82bd00520a9431e824b0f5e0afc10c806d145a06fc15e8029054a18f43d782bf1472065410c84fd0276009451b808d0a9202841268a19045a00d40a68031145a00d40df82a50c7a092c15f8a39027628dc046824d0a9200a435c86b7058e080c4ba825301ce215c1038062806307d40678049145a092c0df8a39027628dc0468549057a065427e8a19019e00d4152863d0f5e0afc116824d004a00a410c800d04160d4c027803108020a6c02d81e7058e29fc31c875a809307440ff809f041a07a452880ef0c2e1694103843112ea24743ac869d00920554484877904fe019449b8a630a6608aa036ca35040220540368217126a28dc3f782c7123a1d14488854901de090c13c861280b728b451b8549011a1954129840301cd00d651681bf057a00a4152863d057e28e409d8a37011a152412681d51432009427e819504320d5440d881909520a6c067828b0d621adc3ce82c7006a024c5cc827d00b50a2e51c81bf004a04ec51b8a19145a092c15e82a50c7a0afc0df8a39027628dc27e819506aa12a44f881530536206c2a4821903d6) (q (ReplayFast.packedGroup 6 0x38409e815b0fba2952024c1c30d4100e651c8025007228e4012819502b100e65168015042228b4519801d0a9a28e405d803f057e086408d816505c2089c0708038803b28b40398a39003a00fc48b8815009203c432a40498006007451c805300920562029ca2d00e628e400e800300a61784105845b11ee117c05d82bf03ae0b9c08d4049803e0122029ca2d00120afc029401d945a02ec00a8a3900f6282c00e806d01a2035c02d80090006053c51a80510d3601e4222803f04321ee40d481270c1219641f384ff13222a7c1608087011e02042f4840109920004193818b02b61c9409282b510c61c040fd88ad148d021e51682bf0012026203dca2d0012000c0a78a39146a014434d8073007e086408287b90352049c327865f0a12071a03cca2d1472005405d82bf05b60272028ca3310ea0b6c0ca805100f210b203aca2d002a28e405d82bf05b60272039ca3700b728b40048003057e023404c405381020262001c003147100a6516843b005100e651981d90ba20b0200bca350432111434d83c2800b28b400482bf0505000e0028003002e009651682bf04a1005e0298158800b0014070810100ea1f040298a330006005c26d802508be043c0a582c1027a06ec09a80c2804b28b40298a330d3601d40018a35069208640398a2d0006136c0298a3300721a6c002810101c2142403a87c1146a0d2400b8917004a02ec01f821900f6023c046808701020c7c2f0813d00b6243c17084470a9a0f0c52c804880f728b405d82bf074901ce08880f901ea2d3a02dca2d14661a6c01f82bf0432282c036810b055e18940b981a28073000c0ef8a34800b28b400184db00ea1f0451a834900a628cc01f82bf04321a6c0c8800514162a2c159807308be240c32c4005945a08643e0805314661a6c0b4811f0006136c16f82cf146a0d240128017007e002415f807b031606240028a3109fe04f44c8821b0bc22484164820d010215340a082490482016c138876f04fe054c238822902fe02e412b821511da291410285150e0e2a8c3254005945a28cc34d87c10006002415f818b0312191c09c8a310e0e218c01c800511422a84103407b945a005400985e1023101d6516801501760afc04e405b95d628b2029ca2d01760afc16d80150139011e47b8488805f00fc023400b820203840ad87e303b9000e51680090176005402d802f00da329c6498075188a08bc3c387db19a2025c4788a2d00a635bc6ac8859005e28cc05d801700b601b4012807b002a282c00e81ff041a00240408095194e324c03a8c45045e1e1c3ed8cd118b20b440af86ef098e28d40628dab05e60afc124816500160ffc3878e1f01a2035c6f080031ab2086400c85b916962b94350868f073a0242001cde11c3e06c41cf801519a2245c6ac8b09030227d40898a250d4a1a8465e8503084620e415387790ce20bdc0348dbf0116000c08a885c812f00246498ca703b50256516803f057e002410c881b10321424160815b0172098c15a40919b7e0bda045c45108462c1c2508469104212143194053945a016c505801501760afc0178a33002e01b41578165122e2054433869b03ae0d7c0ad805280f728b401780bb00b601b403d8351146a056203dca2d005e02ec02d806d02b200bc51987b9145a00bc51980bb00b601b4000807b02b62a7a03dca2d005e28cc05d801700b601b451a8445064e01ec0c5869b0e4a1bfc22d8a0b122e0afc10c819102d2218c00287e7010613fc0798389008214fc10381b31075020e169865880f728b400a80bb00b6282c15f82aa80eb005450584c080db282c00a8a3c80bb245c6ac81b10f42299c6df84c702ba35ba02dc017005e28cc01f810503522e0a026c59d0b3227e442c4037945a28c401b8b48809727d40894047835208f2017ca2d032a005405d82db16d90096516819d01761914012834f005e1b4451a805700ba28d400b81a4804b28b400b80bb007e245c02382db009603c40128655146a0d5417f844509fa02540594047945a005c48b819d0c8a082c05d803f057e28cc023804d102a075c160805b02b608143ee82eb0332282c5d78052809b28b400b80471466245c0ce80bb007e0afc10c8a350f721a6c0268753023604045c1405d945a28cc15f8a0b175e0762029ca330432097c0ec404d945a28cc34d87b906a60674322803f0c9e197c32c88d909920f9a023ca330351009651680f1034900865168a37011a0afc2a4806d044608fa00eca2d057e066c1554017945a00741988a37011a02ec01f82bf01ce005c5058021020203842848654804328b451c80171416007451b808d007e0afc0108a2d007e005c5058a3701760afc046801d0662039c40a8654804328d405280251466082c3dc823d0c1e064200bca2d147228dc00a8017074e031200bca370b12005c51c80470bd20082023c047145a28dc00b8a39002a21cc51980110a92014c0fb845b146a0c1c40a8a82808f28b451b8589002e28e400a88f7144100865168a39146a0054439827b02b1005e5168a39146e005400b80c4803b28b451c8a37003a282c2088549131a28b400a83a701890076516805d1ab200fc70f81291bc2007440a8854803b28b451c8a37002a162420880090a9226341d388f7008e0afc046822d013e00740108af9014233442758dad1926009c6538a351ade) (ReplayFast.packedGroup 6 0x4c1eb8d59029211740c282b7134e27c43f6805509a2311416e8a371b56071426c8225028a245c62d811d003a35bc0958ac31b7e05e459182f6803f28b400280c1006615e200bca2d002a33440018bd10012324c653817d050d002e5168005002a190415f8651141600fc31b863b05820b842a6810515a600245c18509146e09bc04683570252215c01a4005800628cc3dc8005146a248c51c801f03420092002ca2d005e28e4505801f146600541a484db004a06a4002818b0fba2e54000845d1441001600f8a3909b628cc00b813d08b600c451987b9043200bc505801f054628e4012800b02b21a6c26d80290692084c0bd86ff10d2067c14e80570436268c0e78443000900c65198003005e282c00f82a3001606ac30b80090f860a846df87b9043228e401287030d3605a40ac8d6f1c3e31646538c9317a2019c3ed801519a229e405e815f0dde024c6f0802700a6014403f82951b560e7c0f6816a802f002c0178a0b003e0a8c51c802514aa005a005ca2d005e282c00f82a3000628cc3dc8a39004a1c0c0ac8d6f1c5e387c1ca8c59194e00246498bd100ce1f6c00a8cd114f202f40af86ef0126378410c810f0216032442e84d5152a2b4401881030002014c03b86a111f6002c5168a330d3600243dc803f057e086406581730eee05b4124808d0c4d002e24c800b04ed00c6017810b1416007c15182191466043c064810100061ee451c80250e0606a443e82050b9a21a4104860902e2032a017ca2d003e135451980a7103620640ad802e803f28b400a8a331472007c5188189006228d40248645009e282c053881b1032056c017404f945a012e009862a8093007c13d4031803e28e413d81a503fa01b200fca33153e007c027891700920404070815b021e14243f188ed0c6600c46b7884b1ad900c6001804901c228cc3dc81a1145a00546688ca70012324c0018bd100ce1f6c00f80d1009e245c024810101c214245198a9f02b61f8c319810f11da06f406b840b152a356442c8a79017a057c3778157057e00fc08588d10492000470f8a0b1472316404987b91bc2009c10c8053188a01dc56186a100be0a7c1cf869b001636fc01889f5022602bc05b8dab09d600640288a7f091d01260ac8a351ade356400a8cd10012324c0018bd114f202f4033815f0dde131c70f804f003e282c51c8c59194e1f6c0498a331bc2009c3e181ab1b7e185c0258a3300061f0c6df8a9f03520b0470f804f003e282c51c8d5918b2329c0048c9317a2019c3ed801519a229e405e815f0dde024c3dc8de1004e000414c8a19040a1f746228dab03321c0c56180490a5a05e417b404b80a236ac024828f073e014c622807f15860114057804a80a728b451c801514dd01465168015057e02341168a210ac2199c47b404f978228b40018a33153e013c0ad8a370012152462c8ca719262f4403387db002a334453c80bd02be1bbc0498dad009209d40468d591bc2009c04280511b5a012451b8a330f86153a028c159010e06a43e18a350fba01ac102404f945a28dc15f8009011a08b462c8ca71926000c5e880670fb600546688a79017a057c37780931b5a012413a801f1472356451980270002158402781810a9e2f04042839d00de04843e1404f945a37844fa8a37057e0024046822d0002158440c81090a92387c6d6801f147235640018a330f722f440338c59002a33440138219194e0e7c08981590286021c34d8d6f009e05e45618c450242152c0a881b702d201a41b1839a809f28b46d68a371472356462c8a33002a33446f0800317a200240138ca7030602ac3e181211782311403782e4809328b46ac801519a20024649800317a229e405e806702be1bbc65387db18b2009c0308058803f28b40018a33153e356462c8ca70012324c5e880670fb600546688a79017a057c37780931bc200fc013804f020203840ad8b830a1228dc6d688551782021402c82750092311403b801f030227d42c7811305821f7c05581291636083a027ca33153e00ba024ca2d0012023415f8ab4803f28b40018bd10012009c653808500c60e7200ecd6f146a0024649800317a229e405e8ca70fb6057c12e4017843228cc02783848007378451680171ab2329c0048c93000626841e3801519a20ffc05d821d0b2a1bbc3878a39057e027416d8a3305be0b3c3e0801d0a9a007c00d803f0432014c40a881b103235bc0ad81af098e24fc15a811b0d02062c02485410a8e0bec028819112c2020a029ca2d01760afc02d8a39002a027416d8053146e005c6ac8ca70012324c00189a1078e33441ff821d0b2a1bbc3878dab004e3164622822f0d261f6c54a80590362012416f82cf003a387c2a08547073e0bec584818113ea044c5128a2d146228e400a80bb057e027416d80171ab2334400480031342324c65381db0d421404352405b945a014c51b80bb14720afc0c4811b014d014e2a4801c80a338bc70f8af90a92051a024cca70012324c5188c45045e1e1c3ed8a950092037201cc18105fa08dc069401780a628b451c801501760afc04e8003007228d4028816500ea136c012834914160abc00b821b021e06440414017807228d451c82cf003a15042a382df071e0d240018a39146a014407f801680a728e400e8039146a000c028807509b600942a6803f04320b84113845f0296))) (q (ReplayFast.packedGroup 6 0x1c0108dbf00360c9c00e847b0b0200e41f4804115f1006e5168003001628e450584a90336004451a801700120afc2008561010219cc12483ed062e006a010ca2d0006002c00a800919260afc0f98c5905a207c45e8837b19a2004408e8a0b1bc20bda00fc00f146d00760018011146a28e400b838c800f002c51c84d901a2035c44c8ad9000e00e2006c003145a35640088d6f002a002400581f117a20afc0f98c9319a228e426e807f10b22ae426c8c5905a20dec42386ef098e047451a8a33141613d42268bb7033a387c0118057003e0034008800f146900366d582210362273400b89a3062e00346f0824908f62c24038839f0102007423383db13c60082011c011146a008c0018a2d0016005415f81f314661ee40088a35001e000c5168917002228d40058a3909ea387c5058ab9176e35646b78015001207c45e882bf03e6324c66884dd00fe216462c8a3105a20dec42386ef098e36ac110802b0006004451c8a3509ea136426b802d0006004451a800b147213d450582d9046100b618b801b065228b4001801500160afc51c8a0b049e065a015c249011e003458480df0e0614b46f08a2d000636ac00a800919260afc00581f318b20b440f88bd106f63344008811d14660ab450582f71b7e24c4180833b0fa2182c331810b14d5008e0078a368043373c17b401f802228d40078a36801b28b40018011146a28e410f800d0111006e001826b04ca004451a80e3071100465168003002a002415f800b1472282c0088a370036065c0fe81870102093c124401b802228dc0fe8003145a002c00a8a0b0036091c5188a3900020afc0f98a3303e2174c04e82af0f8226640e0818f026e17743f88a2d0006005415f800b03e628cc2e988150b09006e5168011146e00540058935057e28e41568a0b03fa046c3d58a31003628b40018011146e005400482bf147207f404e8081049e092200dc8f713f600040c74011945a000c00a800900160afc0f9808d156a28c40ac400f800628b400a82bf011a08b40058a39141601f450c88f71441002e0078a370016029a007ca2d0006002404682bf0492093c51c8a2d002a0afc046822d0016027432080c1017e15842f083110b4628d42fa81ad1165002e0018a2d002a002415f800b01b628dc51c808d0492003c12780c10139003e0018a2d01b628dc03e8a3900120afc41180ac801728e40058815146a13d427e8a3309fe0864007869b020a04cc0084013818228b405f82970526280a008c08f034e0794102400f945a000c10c84ff00120afc27e84f514661a6c0828133034e08140ad860f14d609b4124400b902a000c516800b00120afc00d80231552023c08281e50a110036001801b0151002e51c8003145a002c51b821f146a0d5400482bf122e003413585530a8209245c2808f01020084103802b03fe17841938041001e1094314831d07b22bea007c0ed01ca23ba006ca2d0006005451a8017043e0d5415f801310362064016800d001e004406082ff08020274103856f05960e6400f402d946a00b410682ea805b000c5168009002e0afc2f088ef09b20c5c124808f03ca0baa015ca2d01820bfa010c0030aa60eda00fc397148900760018a2d001207fc47b8de105d22e144fa8e2f08ea38fc0694013945a000c1aa89a3146a005c10f800b146e245c044801d05aa0b2c00f8037005a00ac0218012803f000c5168355146a087c10383230712206c40c8b990c6e0baa00eca2d00060d544d18015146a005c10f800b146e245c04482bf04aa027406080bf12a20c8c19382070c3600dc016802b0076004c13282f4802f000c2b882d90461004e0018a2d002a28d400f83271bc233440048c93079a2f4453c80bd0f0e211c377811d06aa002c6d58a371c3e35bc00b8641017e242c2f088f7002624c44d38dbf0ade001401e88ef1ab22c8c26e84c700ba01fc533839f10b20114584801c803f28d41aa8389088610f44a888650c8203ac097401d93ea03da00bca2d0006005451a832700120afc04e80130102093c1244013800617840ff88f704b61222005ca2d0006005410f8a3506aa002415f808d0ac601f411685c90492099451c887b0142030417f809d03c6081c16c832306320c5c1c48345094e038a002ca3909b604ba001ca39145a00140058015007e005c0018012802f28d449a8145093a179451b891d1416023413488b3062215844704013945a001427e8195001600fc518827b0c8a137448b8013145a0054505804a80271954166845f1589000e0058005007e004c0018c45003e008448b85b1102e0b32001c003007e002c00985e5126a35bc0dc8dbf020a387c00a8cd11bc200246498bd114f202f40138ca7044a047400b8417003a002c01f89170376233c0c981e5118a06ba00ecdad05421e846ac839f003a153c4fa802f145a002c001803f020a2f445618c5b03522a7c28482eb05822f0412987df0b4d00be0bc81830225005e00a8cd10012324c0018bd114f202f4112815f0dde00fc00580130bca24d408e8d6f020a06e470f8005032a37840138ca7146e36ac48b81bb119e064c16681e5035206bc22f8bc11176316c39180171ba22b0c6ac81ed15a2011402680af13ea0e7c0bb4013945a001427e8e1f032a002c00a8cd11bc20024649800317a229e405e803f057e009c6538a0b08de) (q (ReplayFast.packedGroup 5 0x1fc56880071b56299c51b84db0026062c0ef8e2f141600a4012821f1c3e047451980d101ae0ab447d8de1028e38fc720897d0736261c25a8983128e19bc00e816f12620c0430588e30c82095446d82bb05b225644ae843f03a5001e008800f146900060008003145a005415f800b141628e40088a3506a2065c1a98009049e096c12480810bd217840234001800628b400a82bf001607cc51c8a331416001c00680171c5e00640108a2d000600540048c93057e002c0f98c5905a207c45e8837b19a2004408e88470dde35bc6ac84c7003201fc42c8a35001e36ac110829f1472001c009819d0336062c5198a31153e005c717800d122e087c06880d70f821c0c00d800108b61e6c1488de1003e0924133808900e22c240018a2d0f820054004800b057e07cc51980d101ae0ab450589f50b1e0bbc48d869b02b6093c6e1843f049236fc0b1808f11521894102854d046a07aa010c1970002116c6f0879b0f7228b400180150012324c15f800b03e6316416881f117a20dec6688011023a211c3778d6f1ab2131c03f8859146a003c6d58221053e004c0c58a3314622a7c10f80d101ae282c3818291003e0924133826d011201c458489f50b1e0bbc48d8dc302b627dc6df401f800628b400a8009001607c415f81f30026062c0f087031b56245c6688c9318b20b445e8837b108e1bbc0088d6f1ab2131c156808f1c3e007419c86290472000c51680150012002c15f81f314662a7c48b82ad0c5218943f3854d0216177411a80b910fa2bc200eca2d0006005410f800919260afc00581f318b20b440f88bd106f63344008811d141636fc08382f708362be200dc003145a002415f81ff0102093c1244013945a004451a800b1472282c00a82bf0556004c1584019945a004451a800b1472282c00a8189048e06144954017802228d40328a38801b004451a800f146d001e0088a35003e004451a8e1f001e28b4001800d1c5e35640088d6f002a002400581f117a20afc0f98c9319a228e426e807f10b23164168837b108e1bbc2638a351b5608840038003145a245c00a821f19a2002464982bf001607cc62c82d103e22f441bd88470dde00446b78d59098e047451a82ad09d600642698acd15f22aa45c38117011e153419d8de1020d001e5168003002a002464982bf001607cc62c82d103e22f441bd8cd10022047451c84dd00fe35bc51a8dab044206c426c821f1466034406b8a0b1612005c25c84f905020ac40038de10596051c17b81d3073636fc336816e802f000c51680150012324c15f800b03e6316416881f117a20dec6688011023a06c451c8ab909b2135c10f8a35002e) (ReplayFast.packedGroup 3 0xde1145a000c000800b002228d400a81df001207c415f81f31472136c009818b004a00140f08a33192633445e88c59069200643dc8703000e28dc168837b023a36ac1ca8d6f108e1bbc03f8ad114ce06c470f839f001e000c516800b1472000400a82bf03e600240f88011146a324c6688bd118b20d2400c8c45004e00340ba8bc10a75003e2ee816b022a36fa002ca2d00060054004800b057e07cc0088a35147200041a484db002606745198a0b09fe04f4002845b0102065c1278248801b28b40018011146a00041ca8d6f002a33440048c93057e002c0f98c5905a207c45e8837b108e1bbc51c83490032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49008002000008000009000000000000020048000000824000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49008002000008000009000000000000020048000000824000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49008002000008000009000000000000020048000000824000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 59, 87, 90, 101, 156, 159, 183, 205, 219, 228, 231, 234] 0x49008002000008000009000000000000020048000000824000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
