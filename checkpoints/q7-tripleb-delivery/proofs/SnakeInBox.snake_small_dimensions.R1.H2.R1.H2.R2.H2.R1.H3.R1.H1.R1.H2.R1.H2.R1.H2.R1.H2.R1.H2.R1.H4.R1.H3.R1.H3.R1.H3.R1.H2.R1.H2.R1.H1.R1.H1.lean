import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d21e434865) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xdc5b1360)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbf57723a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5a034)) (.fork (leaf 0x1be27c4d897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de39c678af)) (.fork (leaf 0x16e27c4c897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe75c738c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xce595242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1318b2)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc578a7)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x12e25449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe2dbe24e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc6d8623e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xfedf63ea)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61cc31853) (leaf 0x13a844))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb6565234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbe15c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10ae0e264)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3545a895)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f23c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021c436869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb255d2b8)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeadce252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043f841) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1328b4)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23646a899)) (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2644a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x128820)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xca58d240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba1540e815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1025fd260)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba56d236)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12c828)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd95ab248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10d613424)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3345688d)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023846f8d1)) (.fork (leaf 0xf21dc39857) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x6a054)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf95eb25a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac738e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1298a2)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee39c71867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x122894)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x106605262)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c23646b859)) (.fork (leaf 0xe21b43284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3945686d)) (.fork (leaf 0x16625c49883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe3dc024e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc8589310)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x19222424809)) (.fork (leaf 0x1c629451883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1005f93f0)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf0dda256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x124898)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10c611266)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d61ac2582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1be36c4f89b)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe0dba24c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d639471863)) (.fork (leaf 0xee1cc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc4d82302)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f899) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61d439833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4561234)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xecdd2254)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123896)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x109e0c264)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x1378be))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c668cb)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5388)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c718c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x1035ff260)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x7)) (.fork (leaf 0x10f19b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf4de2258)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3b47586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdb5af24a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10e615428)) (leaf 0x1ea3746a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a432829) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb2362)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ea1d432855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x5d03a)) (.fork (leaf 0x17e27c4d81f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xf85e925a)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1d239c728e3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4768b1)) (.fork (leaf 0x16e27c4b893) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c63867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140850))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xcf597242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d452825) (leaf 0x1528f4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x105e04262)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1b43584d) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ee39c5b8a7)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da394668ad)) (.fork (leaf 0x1a625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe35bf24e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021e43a839) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc758730c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1322240c809)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17627c4d893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12b8a6)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x19224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd65a5348)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22c454889) (leaf 0x15687c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x133836)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 14 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee35c5b897)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a224447889) (leaf 0x144858))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe05b924c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc3d802fe)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x640a813024043084)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfbdf03de)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb355f2bc)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b22644b889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a824)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10960b264)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16a25449815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe5dc4250)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x102dfe260)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbc5712e0)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf3de0258)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239464869)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x12581a)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x20238440861)) (.fork (leaf 0x1da2b45288d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x10de14426)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be33c4f88f)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdedb624c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc33857) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11e88c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb155b2b4)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce38c53867)) (.fork (leaf 0x2022043f879) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd159b244)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23646b859)) (.fork (leaf 0x1da1b43284d) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba354668c5)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3345686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c124e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x120890)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c629c51883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf1ddc256)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x11e23445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xd85a9248)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10ce12422)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21b435865) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12789e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11f88e)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfe5f525e)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5563234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x149862))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xeddd4254)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda19426845)) (.fork (leaf 0x1622a452889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10a60d264)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1be36c678cb)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x117195) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc638a)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239c71867)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x103e003fe)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1d439855) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x11d80a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x4e01c)) (.fork (leaf 0x14227c4781f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xf5de4258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d638c6586b)) (.fork (leaf 0x13e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xdbdb035e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1348b8)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21a432849) (leaf 0x110619430))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdcdb224a)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x5b036)) (.fork (leaf 0x13e26c4781f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf7de825a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde1ac2782f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be36c6b8d3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc8250)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b452825) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105603262)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda1ac3284d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c578a7)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x13625449883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe2dbe37a)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea394718c5)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc758723e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xff5f725e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb6d66234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12b826)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x15224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xde19c27847)) (.fork (leaf 0x1722c454889) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10ae0e41a)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17e2dc4f897)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc39837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc357f2fc)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfbdf025c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021c434851) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb2d5e2ba)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xeb5cf252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239c728c9)) (.fork (leaf 0x20220430841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd259d338)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x108e0a264)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3582f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c678c7)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1288a0)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xcad8e240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1025fd3f8)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023fc60881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12c8a8)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd9dac248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1b235c2c857)) (.fork (leaf 0x1da2c45688d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10de14266)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca13424845) (leaf 0x17e2bc4f88f)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e2bc4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12689c)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21dc39837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e80c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x72064)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12e82c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe95cb252)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043f87d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd0d9a244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153876))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x106e06262)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1b43284d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16626c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe3dc037e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120810)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba1340e80d)) (.fork (leaf 0x16629c51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x130830)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb8d6a236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf15db256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd7da8248)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622b45288d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10ce12266)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x17a2d4568a5)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12781e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11f80e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f899) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12f82e)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1cc29833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb4d62234)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xed5d3254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba15426845)) (.fork (leaf 0x1d22a453889) (leaf 0x15587a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c416)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac668cb)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc6250)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c718a7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x121892)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1035ff3fc)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d439865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbdd742e6)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x87)) (.fork (leaf 0x14227c4d897) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xf55e3258)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19a2b44680d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xdbdb024a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x134838)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61bc3686b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023fc4087f)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdd5b324a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc39867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc0d7a2f2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6604c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf8dea25a)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da3ac728e3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1478de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x129822)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x122814)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x105e04406)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1da1b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3946686d)) (.fork (leaf 0x13625c49883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe35bf37c)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x133e604be))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc7d8830e)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x15222414809)) (.fork (leaf 0x1101a1) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe618c29833) (leaf 0x125643274))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf05d9256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x15226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x124818)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1338b6)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 14 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d61ec3582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec4f89b)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe05b9370)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc4581300)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61d439853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11a804)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422644a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12a8a4)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d239c72869)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123816)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16e2bc53827) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b414)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc3382f) (leaf 0x13783e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1a233c668cb)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe65c5250)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3983b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcbd9031e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x102dfe3fa)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439865) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x85)) (.fork (leaf 0x3342e84f09c1362484501a) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf45e1258)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239454869)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x12589a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xd219c32863)) (.fork (leaf 0x1da2f45688d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x10e615266)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 93, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1de33c5788f)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfb5ef25c)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xea5cd252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043f861) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd1d9c244)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x132834)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c4c859)) (.fork (leaf 0xe21bc35867) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da394668c5)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe45c1380)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc9d8c240)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb9d6c236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf25dd256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13623445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd8daa248)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2c45688d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10d613266)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21b43584d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3945a8a5)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe25bd24e)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d2394718c5)) (.fork (leaf 0xee19c2b837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfedf625e)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb5d64234)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xee5d53a8)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xea1942a845)) (.fork (leaf 0x1722a452889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d418)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac678cb)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe75c7250)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcdd94242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x131832)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x4f01e)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12d8aa)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19e2444788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xdc5b124a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10fe18268)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d767ae8c5e9f933d7462e4fc79eba316a7e2cf5d18b13f0e7ae8c569ef73dec5be4fc19ef62dea7dfcf7b16f13ef67bd8b769f773dec5ba4f619ec22dba7dccf6116d93ede7b08b6a9f6b3d845b44fb39ec22d9a7b2cf6516a53ec67b28b509f5f3d945a74fad9eca2d327d5cf6516953ea67b58af09f4f3dac5774fa59ed62bb27d1cf6b15d53e867bb8ace9ee33dc455f4f9f9ee22af27b9cf7315613d9e7b98aae9efb2a847be8f6715253e767be8a8e9f3725ec39e4f9992ee14ea7cbc2130e42262a7cac84f147a214a7c9c97f00f63e461b980da9f1f21dc4264f8d8c4a283c3114f8b92fa00d40644f89856a3ce27c3c5cb0c453e1631485b90bfd3e0e2cf85a113313e067a185330fc214ba7b1c0df12fd3d766298f4718a93d7e5aa85c116ad3db6345868d0d1e1a4479f87cf0fa62662713c97f01b6389c0704e2d930e09b471682749ed3153403f89829ecb2d1c7a28b489ec32d8c5b28f6f8bae04ac4c14f7b96e23d345b94f759636035458e4f7f9efe2cb458d8b1d1eea3dfc7bc8f6b165a3dec5708af116063dfc5978b0b16293dd657a89c115ed3dee58e8b1b15ae26dc56c4f7f9efe3dec7b58af31ef22b947ba8ad51ee22b147b78f611eca3da47b68f5f1eba380c7008a549ebb3d745314f5f9ebe29c27b6cf6d14f53da67b48a889ecb3d9454c4f619ec22aa27b7cf6f156d3dee7b58f791eee3dc47b98b0716122bd457b8af115c22b8c56b8ad915a22afc5588f7b1ece3d8c5488a93151a2a0475d8a7e9ef72a8454d8a9d01b23dea7bfcb0b16313df67be8a7d1e8229fa7becf6315013dee2bf897e9ed72b9c7a58ae89ef33ddc7ba8ad29eef3ddc7bc8f6b1ece3d8c5518aa5153a2a445498a8d15023ae453f4f799ee62aca7bbcf7115813dd67ba8f731ede2ad27bacf7115853dce5558f4915593dc655c8f4315753dbe7b08f6b154d3d867b28f61152d3d967b48f65150d3da67b68f6914f13db67b68f6f1c0237fc5294f6f9eba29827b6cf5f14dd3dae7b08f6715293d867b28f6115093d967b48f6514ed3da67b48f6b1bfe37f45284f6b9eba297a7b4cf5f14d93d9e7b08f6315053d867b28f6114e93d967b28f671bfa37ec5274f679eba29727b2cf5f14d53d8e7b08a731ec63d946fc8df714953d967ae8a589ec73d7c5334f619ec23d8c6fd8df914993d8e7ae8a5a9ec329a47afc97914c93d764ba8a569eb70024503800a9eb30024502800a9eaf0024501800a9eab0024500800a9ea700244fa800a9ea300244ec800a9e9f00144d480069e9b00144d380069e9700144d280069e9300144d180069e8f00044d080029e8b00044cf80029e8700044ce80029e8300044cd80029e7f25ec4bb89949e7b25e44ba89929e7725dc4bd89909e7325d44bc898e9e6f002c4b980089e6b25bc0054f3392d6002a798c96500153cbe4a2800a9e5b22340054f2b9116002a794c88900153c9e3a980069e4b1d440034f238e9e001a790c74d000d3c7e3a580069e3b1d240034f1b8e8e001a78cc745000d3c5e3a180069e2b1d040034f138e0e000a788c70500053c3e38180029e1b1c040014f0b8dfe000a784c6fd00053c1e37c800a9e0b179c0034f038bca001a780c5e3000d3bfe2f080069dfb177c0034efb8bba001a77cc5db000d3bde2ec80069deb16b40014ef38b56000a778c5a900053bbe2b080069ddb157c0034eeb8aba001a774c55b000d3b9e2ac80069dcb155c0034ee38aaa001a770c553000d3b7e2a880069dbb153c0034edb8a5a000a76cc52b00053b5e29480029dab149c0014ed38a4a000a768c52300053b3e29080029d9b147c0034ecb8a3a001a764c51b000d3b1e28c80069d8b145c0034ec38a2a001a760c513000d3afe28880069d7b13c40014ebb89de000a75cc4ed00053ade00384eb00093ad600384e900093ace00384e700093ac600384e500093abe00384e300093ab600384e100093aae00184df00013aa600184dd00013a9e00184db00013a9600184d900013a8e00184d700013a8600184d500013a7e00484d300153a7600484d100153a6e00484cf00153a6600484cd00153a5e00484cb00153a5626380089d27129c0044e91894a0022747c45300113a3622880089d17113c0044e8986fe0022743c37d00113a161bd80089d0708ec0024e818472001273fc237000939f611a80049cf708cc0024e798462001273bc22f000939d611680049ce708ac0024e7184520012737c1f9000139b60fb80009cd707d40004e6983e60022733c1f1001139960f780089cc704ec0024e618272001272fc1370009397609a80049cb704cc0024e598262001272bc12f0009395609680049ca704440004e51821e0002727c10d0001393608580009c9704240004e49820e0002723c0930009391604880049c87023c0024e41811a001271fc08b000938f604480049c77021c0024e39810a001271bc083000938d604080049c6701640004e3180ae0002717c053000938b602880049c57013c0024e29809a0012713c04b0009389601580009c4700a40004e21804e000270fc025000138760028023000d386e0028021000d3866002801f000d385e002801d000d3856002801b000d384e0028019000d384600080170005383e00080150005383600080130005382e000801100053826000800f0005381e000800d0005) (ReplayFast.packedGroup 6 0x3ce28abc54b0b193dd62ea861a9ed70cb441389889ef3262c1c68423078143a622490e89eef3d042794f7f930e1d6c48987969f4f26043358a1f0ccd3ea64c185cd0d1a1a027b2c7e10fbe3cea7b0c97f1ec626d40724f7b862e0c4c4cb4f7d90a229044265153a2a63df47bd8f611f622d847b28fa91f4e3dfc7bb8f791ed62d0c5988b4515ea2c2c7ba8af516622b1c05c897c9eeb2b3c5718f7515ee2bd45998b3115ae2b64069857b12fd3dd65788adf15de2c1458a8f7516513e9e7d38aff16162c4a7d4cb0b1f522c545958f7f16893df65bf8b88a2a72e2c5cc4f7396fe2e1a7d8cfb11ee63dc459591531f522c5a7b9cb411ee22c9458d8b1d167e2ccc4e18b309ee3454c5858b12a2ab3e9457d51539f4a3e9c5804fa59f4a454c8aa8f711ee645447be5155a2862b328a9d13b15b9454654d850f1539453e6228f51188d453663f8f4f1901452e6468777191d45268a4897f1a8e0ddc6a251499a8a221c6a35147a28e262c6d289291b4d451e6d290c31b4d43be4c68dc521de370a7d0cde51eb2379a8a2cded1eb637ba7d4cfa7160a3ea489d8f7915c13e9e7d3914522863e828a2d13b15bd450e56389811592406c4be514198e6089c638513f82fe260a89ec5bf0cc544ee56b8f6915b144e679f91379e963cf289ac21f04a607ea899c5cb0c4144c64c58f1b1e2a22aa897c7150f2d44b64358869133144ae8778472a2531a3c3469004a2433d1c1239120a24f1eb43d38f1b0a063cfa892c7bb222d448e498890f1209448610181faa23f241c51f8900a23b19a44c0511b8b7e19a288ccd8b07f6363288bc7c11e7d445648a8904a2271d6c4898904a2230a74887c7b9130d44361c283e907ad442e4c1897f0a82163c7758682a213362c1f78d8ca20f187c87e8ecd1e7d44164c588b1146222ca776c97f1dc63bb42c75103a1f61a6c81c5101900a262287fc661130143f630d8ef70c3d43ee34f86a3200943e614f82991e7943de37485cf0c3543d64c1818702fe01cc79e8193031a265a879cd151a2e421441d89889f130ac47c450f18312260a877c48121ca262a876c46f131943ae1828e75061543a611283d2a1cf225444b8f3aa1cb25544c050e3930e09d4716898b07920f047408e5f1e7943867398f3ca1bf107c2128996a1bb049c0bf4f338ed61dc479d4f0787ca0f9c79e4f2b9e563c1c7998998a1b702840518f38a1b30e941d18f389dbf25fc2c88edf0b19435e7e6826ea1ab06e40e189d70d79434e4038988a1a322b44c550cf9236245448f898b041e09b2866c9410c35432e6c588d71b1943267f88307218f20dc41e8f3ea18b23fc862838b11fd431644c898aa18710b448e8986a183116c22b9030a17f08741f290bd87ba27141eb50bb930604840ca8180a0a70a9482950b990e221f44cc50b78c8619044cc50b5805e25f2859c75f1e7542c63118a0b0c4142be417882b1e7d42b646c88df133142ae8028792a153227444d8f3aa14f2ec45e250a5941a165a851c70f10194286071897ea13f1aec4c2509d8b66260284dc80f13113bc61c28ef0a13306e44c250978802265a84ad0390f21424e4bf81e101c942462da85aea11f3b747728592a11b36cc7aa8db4a117273c0dc5089930a076481e5087871a11ca842cd150636345a841cd8b1b1a23944738f3ea10325fc0f480e4a0ff03944bf507d9e7e41ee38a880ea0f31ba43768f62a0ef0e144c55075854a11ba839c97f1366037a7b4c07d1ed225fa838cce919f941be49f875b120541b66a88f531aa541ae49f890aa0bf373c82f506992fe078406f5067872e11a2832c9ed08e1418e3438982a0c30e34235503fa07e376282fd03f1bad41368268988a0bb23444678998a0b71d8c3c750598dd21b8437a903d13053bc623f84729e273c4c7785057930605dc82b8980a0ab085482a50578d1a1a1a82ac71f13153bee2fd8efb0bf1414e23f846ca0a316ec79f504f8c9e16ba826c2d513be0b5a825c6d1209318ac31150478c5618bc4cc50459b160fa46c650438f5a283c3d55041930e1e3c51b878ca07f374c7ab8dd4a07b26140b59030a07721fc42850398f661ed44cc501fa03e261a778cef11e7540de39a87a2a06b1e9451b87a2a06706ec4c24ff39fe62622818c1b7130940be1ec89e507b540b637086b4a057246c49f90298eb6240a813c763120540967ab84a8a04707044c2502188da263280fc7570e1e1e3a80ec245047e3ce280dc0650a72262280cc98b07820f2472f83e51e793fbe1278feea02f04a41e950158c7619047f850138ba2186a808cf450b6616ba807c1c113a606ea806c319062a3cf2805c6992009402636486cb1331401e3d38a350f5540163db87b11e7d400e4c284bf02e6051c0db5001930e13e43db87929fff0e1423a4ffd872e3fee24b84689ff321bc43c89989fe320847f84ff790c2216c4cc4ff5857a0afc79c4ff39e3e202c7f8c8251e7d3fbe1248f389fdb01843314feb9306125c03a817e9fd31894511861e9fcf14e44be80d11fcb03a40758f3c9fc7260c24c807902fd3f864ab84709fbf12642344fdd8e32234c4574fdb8fb21f6c79d4fd988d23f5e15c82b71e713f564c18189138e061278fc989100e3c7c4054fd38906198a7e8c97d06aa01940644fcf855e0ab479c4f8f8fae3e3a7e6c28d05263cf27e5cdf51c09)) (q (ReplayFast.packedGroup 6 0x40fe6e8903ea1df370487752b99b7e43ba8d3cdbd234d42366d1908ca56f36848464f9d9b3e3e728a4cd9d1f393d9e6a18f669f3f35047cf506d9a7e41b48a48d4aa0db41b46ab52b59a064ace67792b199be4abe664918f996645068a58c9e9f5b31bc7d64fb598da3ed27dbcc6b1f6d45366338fbea2973f0c8a5914d18ca450463a514da29a320a8a5d14b19213d7661a8f5c9f9330cc7e44fc798623f1a8a7cc2d1f893f0e9568fc3229e30ac8c78c3aa29f453c62452ad982a4aae5ff92a997d24a9e5e992a597864a8e5d78fab973a3ece8a88b8c9f772cdc89d5151a28e45447dd8fb316b22cd47d5515196fe2e028a3cb1f1f432be45864fa3951a3e8a8a2ca8b1f453f2e7e591451f4237aa8a2d1451be53f2e7e591471f4237a28a3d1451be142368468db1228e36aa846d08d1b713e767ce8daf228e36a27ced08d1b6d3d9e7b391491a9d3d9e8368d5a9f3f3e7c8a48d4c9f3f41b46ac5143a28645246a45143a0da35527d6cfad2286450463e5143a29a322a7d6d14b19313ed67da8fad228231ea7d6d14d19113ed68a58c969f6f3edc7da914118f13ed68a68c869f6f452c64a4fbf9f7e3edc8a08c769f6f45346424fbfa296324a7aecf5d1f7e463c6214fbfa29e31427e4cfc91f7e463c6204fbfa29e313a7e3cfc71f7e463c61f4fbfa29e31327e2cfc51f7e463c61e4fbfa29e312a7decfbd1f7e3ebc5ae8fb69f7b2dfc5c2513ba2763ef47da8fad16b544ee5bf8b829f473e8c89d91431f3e3d9c7ce9150a54317144c0529f9ee225f294ecd3b1a724a7469c83571a754a764318988a537221c1bb897ea1c33d1c4c382751c5a43840fd4fd9931a12547ec5299931a12647ec52979e8a04fc0918112a313345468b90f323114a567a387690e6e1c22899c629226540a648d9028a2ff2614370917ea2f712548bd51359e8e44d2949cf43012e01d402d5291922a170c2ff50cd8086143c8665087931a11fc8435053931a0a9423f905313a611ca947d053131942467a29090a51b3d0c03c805aa5173d1c101838703f54a267a2813d024a044a82bc16b20ad4a1e487892f12094a164c183cd079e05fa941c98d05763f7a7fecffd13193e062b886511f0138d67208e3506114a0671b8e45061149fe18789b5061149f64278a1910ad49ee4c29099139206f293cc9810cd628443345277931a11c44f8846ca4eb263423989d308d941ce83990a0a11f423c4bf52739e960252938c471131949be234898ca4db11cc4c6526b8d0a260a934c6811305499e3338980a4cb19944c052638cd62602930c6831305497e33f8982a4bb3d4437d525b85a2262292ccf470e113d567aa8946a4af22bc4c552559eae259a929cf4f0ea949467ac84c4a49f03344be524d8d6e2612925c6b3130949267a58562a48f20344c4524590122622921cf4703f549064058988a47f1e5c4c3523d8f2a261a91dc3c1131548e67a28112a46f0b4c4c4523585aa2622919c2d9131148c67a98380a45f0b5c4c4522d9e9a17a2915cf4300b548a6063897ca44f03444be5225819225f2911c0cb12f94886067897ca43f09b44c3521d9e8200b290dc26b130d48667a7823ca42f0f244c55215877e262a909c3c5131548461e1898aa41f0f1c4c5520d9eaa1152905cf4900a948267a285aea40f060c4c15205830a260a901c181130548060c38982a3ff09d44c351fd84e6261a8fdc26f130d47e6458898aa3ef22cc4c551f5916a262a8f9c78f130d47c67ac896ca3df1e4c4c34f5b9eb625c28f6c6b9130947ae3318980a3d322ac4c551e781ba25fa8f2c0db12fd478e235898ca3c306f44c251df837e2612807d00f130947762c9897ea3b73d0c29751d98b1a25fa8ebc59512fd47562c7897ea3a716444bf51d18d6a26128e7c6b1130947367ad84c8a3970fac1f88996a393246c2fe51a59e8a19540b585af0b9e260a8aac98b124a43948684f71806a13ec4c34faf9f5e3dc459d8b3d16662cc4585897d01e225fc58d8b21161e455457a856f15ed3dc67b88b1b234a25f45858b0f22aa2bd404f8af6a38f076c0e150af9a2a42bc68b51c58d6626128e1c25304b23ce28e0c49f025243a28dfc0b1015a3ce28dec84d1472214a8ddc97f03d2010c06d51b9975618c45d651b790fe1d643d551b587223ce28d9cf5b097613228d8c0e112fd46be7a0875d0a1613ca8d6c6291f0d46ae7f490fd0c5a3cfa8d4c831107226628a8d151153d3dc67b88b24a1df43bc6e451a7a1de371a8d2cf71164d450e8a18acaa27744ec56d51a3930601ec0f4913ea343260429b919ca33f1e444c3519d93021a3c333519b888a10d44cb5199998a0a54663519797f61a4c5fe51959a2a209c68b51938b1603728c8cf4f1e79463e61c915b186d46366048c0b17f62ff45f789d517cd462e66287b9198d46264198998a30f19f44c1518584e2261a8c1c97d019226ec06351818dc21ac28bfc56d0d6145f636186b2a2f708941ee517982520f6a8bbc98704ea26ac1385175922a447a8b9c9870a6e21b4897d005225e3cfa8b8c0b30982070a8b7c1270db6260a8b6c5330a6a26244be8349019145ae411881f133145a63ee8ffb9ff626328b3c53922cb25f406889ab0199458e4c5820f08fe0f028b0c49f227d457e3b3915d89ee1e3a8adc6e5130a077c0f389830de225fa8acc17502e6) (q (ReplayFast.packedGroup 6 0x3e5c83e5429a4060f6c1f18f0707c2063c4cb54278392246c7c2542584ae094479c542382ce05a479c542180de49caa0fc7a714661ea2a0ec5030f4d506e4c384f9125a4ec29ffc9810d1a4ffa837c91b20dd50666bd904525be360c6c993c8a82f318482a8c62a82b3d1c79c54139a724c6469d541198c23e5c63153c587c64f12a07c71b116d50365fd86a117f9502e0e381c5132d50262d892089d83175449c8f751d82188a9f6c68b27d9501e79f912f0e2a5016504923ca80714344bf537393061a349b94f7f930e1c6c7bf511b8392446c4c05401a03648929ffc981039216e488e53fd96662cc407d81011e794fee9048f3aa7f3088c85e4eff9dfe44729f7d3ef12fd4fde0f193f5888e47329f9cf3f1fe24fc6397881ca7df07848f253ed8d2226629f5cd0d1a414fa602e922aa7cf348469853e598c24de463153e3930a07849f0c14320614f7e9e885fca7bb076c81e53dba00a3cfc9ecc72f0f594f5e3479264a7ab1c5c8f753d38bf23b142ff51c9a3924f4650d85faa79f13e448d862d0bf54f366b98d831b254f2e39d89370f593dae7b58f3ca7934adc8a4903f234e3dcc82f8fb8a78f24f47ad53c587c2265a9e1c16b13064e6c50a938aa7831cd4388889524b14efe3478f3ea77b078c4cb53bb83b625fa9dcc25704a245629dbc91b1272240a9dacbd917dd4ece4c384f912364ec68cf8a2d23dd4ebe282893f0f4d4eb63479260a757261c8028f3f0e2e3dfa9d4c53710214e9e1f0843707b54e96347854324c14e8e4bf888312fe152c28691d8a743434477f91f4a73f13e48cf939d9d9a17ea9cdc9830b921a349355399930e244c9cbc71b20fb47cc763923e9fe726247f98ff10a6e41f29cacff11e7e1c54923538b82d64e2c4c153938a8e476a9c8c43108354e3e4c281c503a2403a9c6c985038a073c8f0538b8b92415a9c4c983093e04a48d153879e7e3c9478e91e8a1cb255c8728988a6a3262429b9350a70b47ac773911ca7071f1c3e18998a703262c99e934ea6ff262c2df892923ed4d169a28982a6fb49bc24c8982a6f71b0c35e53799f2e08444c45117a22e1a843529378a22f1a7435286a70d42445c4cc53798f8a3cfa9bbc17102de4c5a9bac5bd11ee47a29b9c5cd24d54dc649d8f5aa6df089c40c8304a6db1b0c35e536b9312083418a9232a6d3051c0a48f88a6cf1c648f45365820a040c4cb536392823dd29b0c36b013a0d0a883c7a30f4e3c5c883535f89ee3dda9aec389070e3ce29adc3a113194d6649f88fea6af47ec4ee91fca6ab2624299895326a14d4e7708eeb23b94d464c4871b26194d3e4c591f523ee1c5c2de8f3e9e4347dc79090d0a69b2174432905c9f3316f4932533b93124cec7cc534b9122224c79d53498d861af2897d12f130d4d1e4c4853724ce3bbc92053458a821a3c9a1d063144a49829a0c70f25294cd64489334a67f056c0b0900ca67b234c46a8f3ea67701944be50f1930648044dc90f0a673245448553378496029498e53358e264a528dac38f23694cce1009242a663088c9214ef19de22632727ce4f1c9a49ba997d24b0d7a05ac36e8982a65b263424c926f265705c40b78f38a65308149215327824648e2992c39f073a3ce2991c0b306d60d0a990c91b223d4c7e3c1878921a14396872848513154c76018814524394c6e2b291daa6330d6c4368988a62f096c12e8f38a62b1cd492c53138eea2132988d31110c60d5c4c4531190ce261a7cbcf970e3a261a987cd211a4642146848ceb19e94c364c4885f21a54c2e4c286c323d94c261f1848d07b94c1e4be92271362488a982c49f2607049c1e9530180c6493a97fcd6d1b014bf66b68d7ca287358469e9142a5f7346469552f9a55e342a97bccf11a154bd66788d04a5e7332c67052f1a29632d2977cca1196945366508cbaa29f453c8a652ed9802305a975cc0118394a969518beaa55b2f545f54fc397aa2fc27d5cfab178945468a88ba49f7f2e3c5d24fc5a2a22e7a958cb8f173d4ad695992b51a354ace95792b31a0d4abe95792b119e54abe8c792af19c5463e8a0918f199945068a59141196d452e8a58fc51f7e3f0c634514ba296328a7e2d2ab1f8a4ab461752aba5524aac60c52a9a54e4aa460152a7a5464a9c5f652a3a5464a945eb52a39f564a8c5e34fab9f663eac5d94fb3a2a23ecc5d051519f7645445c8517d828645f44c252e99c12381c7a08045203a00b2973cf430142017c0b4805aa2730a7c3df87c9053244e2827c8931e8a17442db904e9eb31b2c7ac886b125625444b650ef8dee14f27d0c9690e7d451e4b485a6a277128c0344faf9f5e2c8489d914716713eee7d78fbb1f422c8a846d08d21dd4ae684692b8a56f4adc95c52e59b123662971cd871b314b866c48d96a5bf361c6cb52dd9ace35e296dcd671aed4b6669a8f66a5af344c69352d59a22349a969cd131a494b466888d24a59f33a467f52cd9982335a965ccc319ad4b266608cd8a58f330c66c52c59f5a32b27aecc231eb94b0e6128f5ca5832fe460652bf97ee30327d8cbf9181d3e965e68be0a2a7454c5de4faf9f5e3e9457e4faf95f22c427e5cddd1f953ee66ed8fca9f8337746f04f739bb6378295ed2bd174d454e95e915317513ef67de8b92a57b4af47b98fc11f723ebc7d88b5ea57b3ef45cb52bb9f7a2e527e5cddf1f95) (ReplayFast.packedGroup 6 0x1d8ca4955699236242aab1d15b0db6558c4c15567a622217c92d55658ebe4962aaed55d1309558e03d913eaac315d4a1a9226aabf456c93554358ada50d44be555d8db64c2aaadd5551c4e43ac79e5559813e15bc4bf55579962333c668918b193a4bba791d23f20fa3c8c79f53938ace4e4aa76d4ed02da260aaaac97f01d201c48d85225a44a38f4911546d8db251b29c8c41d2721554e4c6816b1fbd554615080a706ce52d2aa7c37300f60c12aa6c987041e108c90f51d792fe474c50991d6aa97261c10491feaa933dbc2ea83d6aa8f03b40778996aa8b046c91c55438546088c99955419d063cf2a9fc5bf122a17e2a9ec6e126d941864c6847f20c154ee1a4835506b6215c3ac89869f773ebc7dd94bd163554e6284935ea907520c81a553793161c448aa5143930e486c4f491fca5b34c4494d832f10ad40b62b6902ca8333d3479f53e5a7ca50629e4d3e527914a7694e92d8a82f505c94e9142a0db4a7483652bb9ebe4aea8a7d411229d452e7af9411228a452c65d4fb7a8223eda954cf5f228a4aa460e4fb5a8223ed2962d41125893ef67af8fbca2a345147af9150a57b3d7c95e52afa28a50447af92af1a0945067af9411228a4502978d1451ebe504497852a59ebe451495252a79ebe451495352b3a28a50447af92b2a31f45147af9411231e33827e2d1451ebe3f12955cf5f228a4aaaa9ad1451ebe4aa460b4fab9ebe45147d54fb39ebe45147d94fbb9ebe45147dd4faf9ebe45147d752a39ebe45149518bf09f4b53947d252f99ebe50448a292f8a56f4f9495b508da7ca423295cd3e525713e769f28f9ca2934f948a452dda82e4b7296dd41725b53e7e94e8f9e9ecf4a7469b8f66aa67505c6b15055a82e35927cbcf9720aa2622a98c49b08720dbc0f584b9239954be0939238aa5b3ce47c4952b84460c12a94c13d02823ce28c0d1811309549e0a381491e7154968c68bcf17b1548e35286a11e7d54864bf837323623d8c03b80451e71547ea7c9231132d547637086bca85b1cdca16551ba48a28b4920551992fe02748d85517aa1a39ec79e5515998a44e4663551392fa0d2c0189224aa23261c0189356aa1f14344a087a2aa1b0c741928996aa17261c149803323f9406e80d8980aa13091c1268f38aa0f260429b86a321fd54164c1849f0252480aa81c713116d54064c2814303b2477aa7fcd8b299e3632a7ec98503b6026c8f054fba28a3d7c7d991b9214d53e61478291132d53de43b8858a9eb13f427a8f76a9e7466465c8c9b19494b969f28d8528d24b9495c914929e340fc8d3905f29cd53be92f8a27230d53b63268980a9d71a3c2a09268a9d31d6c48254138d8626028a9c71321a153967af8b8b29ca454aa0bcd5d26b6357a7afcf5f13014f9649f8daca28b45144be5411a82226249f29417130d4a764be929d2826261aa73cde31f9553967de92bca72b4e544c454e38ace15148ed54e1930e13dc8af8f1d233d537e21d841aa9bb15ac283935ea9b70894a6cc43b07a5535e0e48fa323d553564c48537107a4402a69c03b216a4872a68c98d092a3bc2a67c8f711ea3cfaa66c44b087a240aa65c35106b2265aa64c14312014dae1af8342a89351249b58f3c9c6b38d49409226a98f3da42a58308a98b530c79d5375a6ea262aa61c56b0a0e3ddaa60c44b087a2422a5fc21d062a49faa5ecb3301e22cc2a5dc04310fe25faa5cc98b130e1c5c91f94b79e4a47a28d2cf3b0b6e260479d90e7234952d61a483429da33b4475d8f3aa96702a4053884ea963159c2b58f3aa95f18b48e454ad9e7642a42e99010a857261c42f942aa957031405f925aa74b4e944c154a9927e1e8aa53cf3b0b664f4aa52d31106922152a51c5b30bf1528675d8eb923b1527e8ee8ebf23b14eb64c18541275952767918f1d2489526e85a80392439526621e841aa92f055c0a983da9f3326043468f98a92b260434685bd2239524e48d890aa923249ca46548f924a16fc2fc548da186262aa45c205290d522649f850d0f453bf68f58efd24cd521e1109242a90b262c103820121a2244c4c354838e6e3ceaa40c6290b961872a3fcf07205d51f603693e8a8f71224a3cc47708e951de2cd859913314f564c3900527aa3cfaa3ac6290b923e32a03c987200a501aa39c987200a3cfc38b923ea80b501491f541b930e1edca0d54718c5216e47c28a090c013b7676e8ee128b13bae20e8996a7c326140ec93e09dc33b8477591d4a8df18a479f546d8c56187aa35c2e105be42f2a34d0451b25519e38592589dbb3b9476e91d4a8cb35fc6c75463823e0f9c817546197f61a545fe545f93021a3c29b9458a8bb2604364868b24f1516e8088f3aa8b326049328a1b24cd3ebe5858faea8af0edc1ed54559ee24892a29c53124c93e8e2df8980a28b45147b88fa2a8a3329465c544f975618fc5d64e2ba49e48949408e2b1e7951366c588f71b19512e9278e2b244951264c4806306324132a23cd150652345aa22c49f044a0c144f98310a8873d0479c544187ae278c1ed539d89f24e749d9543f9ade35faa1ec97f00f64792a1dd3d10bf94f3e0e493cea8732f445ec54378f6e4ecaa1ac0eb12fd50ce0f09032a86327941ec4ee797f61a5c5fe50c79a2a431c68b4eef9dde3b9c92050d392362402774d09b1dd2434aa17c22307a550b63879258a857)))) (q (q (ReplayFast.packedGroup 6 0x5aa68748449044a27dc1ea56a7a2b258f491c56a5a2b6076ca01861ea11726148459032a48326244319240ad4725747ad53dda7ba261277ecefd1e7d5a863878f6524b15a7e2868f74ad3b456c0ec9260ad37347468f91951a024bd2b4cc93f12155a5e49c946f0c4d5a5631485bb0bfd3dd63748f74ad2705740b1900ca3bf261484c89bf23bd5a4624a83a121d15a3e48a89009f63252492a52c1a5823ec45fd8bfd17e62f9c4ea8be4ad1b12fc86c926ead1758f423f9274a9fb05aca7e4f31a1a23cc48fc5689814e3edeaac924aa0ab331466391990faa261aa14d42913054d9e4c5862f0c5617ac3148ff71e7e23bc9b354a39e82487479d8f712945435686a924a9ecf3d9c82a52db9ece4b6a7e3cfc71f6d4b7695e8bbaa0ab415496e4fada0aa35d2836d06d1a3234ba7dacfb528223eb465756879f6a32aaa99cfb5195141b683695329f3f34cc7cf564d816a5932b42d0851312431c31c863723115a0e3668980a70f26044c585bf12524e142ff911d1d9a3c049c356818ca61b0c9975653a1ce594ab27ce0f2c9d58267549608a843386ca1055b7a3863ce48da95b6a78753b49e15347a68e2602b3fc1c91f4617faa75d4eb130550b63ab942cacfb07247d185f8a863054c0ab9431292d522e1c3948aa90b0814a4253c18ec24f029b7c4a126dd4dfe211937ea6fb2634329864726f94c6e328853326354d063ef9340a63b093c98e5329870e088c994515fa2be261a8bcc49722f13f767ee898aa90f094ca434ea79d563a9aae1c39d2b8559ee12483992a854e4e3f39392ab631efc87c87c9283146be27b91aea213362c6c691092b6159e61c782a3040a44d2adcd5b91309546ea8d8988acef192c298853f23b54ec69d88986a2430e1c1588223224159d632785b324114d5e9ab8986a66b1f7c99a5673a03625d40335671a6f225dc3914fbfa5763efab37d15b0dba403a980d30112f959b64bf806f236158de3259636ac87590c4c1566ba2b6076ca77d4ef130559a63ba87731e75479e4bf90a1137e479a8d2d1a51301599e2158429132d59967458996acc70e641cd8f38a45702ac9155661931a12fc8f1565fa1b2490ab2ec5b323d5596e38d8986a90f0e64a4356599a623e7ab2bc50d0c355956023921caca73cec2e786492c9159464be80312441593e9929486ac9b02dc79c564b92fa029c92756498b6e4822b23c98d098243b2b22c62d0c41590e0ed8fd4ac8301148504ebf92a247c2764cec91d7e1892b1fcea71e7558f61c983951e71577e4c095df23d5535e4c086cd0b7e577ca6b563baa7e262aaf0d5e1131558e64b19275070a2632849d09312fd58de29995c4a127010c84954ad86da0d0a753cea71d461924a565635815602bc79c5633a53e47caaacd55912f958c64bf91b1135a4282b17d0e712014a7694e92daac5b3dc4913562b993a3292b14d6072c1a265ab13c97f236226bc83f5625911e24dc99c56239a3a5886a998d2d20d9587e4768d8ca0d325fc0249068ac3b0be4680546f8c5a51bab0dc7fd0ffe4342b0ccf031e7d585e3b6887f109957deafd8f9510be57dab0ac6dd12fd584e4a691f0ac234744515924aac1f34349f3d3e71f3d58366629111198d582e3cf8cb0ac13439c38992589df73bec8025607998e331414d9605a316261ab01ccc513d6331a97dd2fb282d58061788d00abff261436d91ecabf71f8cafd55fd9efa57ee1528988abf326148e8924b22b628ac90255f7854a2622859c765216557d64c691e313de49c2af9c87f2be314343d355ef8ae615c485453d990ee4f62af6c97f10fe4762af5c89d11fd57a69308a2124d143968728980abcf0f9c0909440abcb571c79d87731099578e4bf81db236157862df891521a1577e51390feabbb4f1407c80ff1e0d576e73f8f3cabb3260c5f291972baf2fbc60255d5887a0f644f295989f7725f45858fbaa79b452482a93ccaba721fc4bf55d190be261aa10cfe52841573e25984ab29f139de1e98e7707b5573631485c90c45572e4c0868d28b15726499893d22d5571e3f287e71e7557163f3854923b5570e15695c1840208fca4355bf8292381c12780312b6556f6018921eab7703b407791cb1fc93bae2108eeaa31b302c8c68be517dd56e68ef89bd206156de10f82a3265156d61cc9330ab673ce486d921c9dcf4a6c43f8e26a8c351847738f3eab630fd44cb55af9306127c86e55ad8156569a84bd02d130944666c58d8d2232425aad5cbfb2a462ff2ad4c987230a276c8fd50d7930e108c86b55a780ee48aaad2c09701323ce2ad1c353132d56866908d931a62360c7cf959fa0aa35caacec1272881566e21e83d2ab3310f41ed55978ae615c479d55959312083491b5593a3ca26ec8f3557d930a15ccabe55918d8647aa950c98b254247a2ac7c22724fd3e5e18589e106114de69bc8f97130d48de4c49233136248daac6cf53133155f6abe8984ab174c44427557baaf6262aac4c07b0615561e41d9254ab0b00fc839558380f625fa80dd01b12f95606a678f491e7955fe01f8f3caafb1b0c925557ba4ae28748fa55799e920c8c79e50d7930e090c86b5577824a0f4a851c98910be428aabac9871316083c87155738e724962ab7c575286a55ba903c983240226cc9035571807e3d8aab7c97d00660d54910556d86aa5532ab5c9392927) (ReplayFast.packedGroup 6 0x4542957d6c32d5e5e6c95e92aea5e35abcbcd92f0a54b5abcbcd92a4a54f5abcbcd92a6a5675b0cbcd96af257a4aca7e2d6af1f894aaeb57979b255554d6b57979b2a693eaeb57979b1f553eceb578fb29f5f5abc7d750a7af36429a951d79b2d5e4a8a7d2d79b1f495396bcd94e5179a2f8a97cd6c32f365abc95e92f8a07f5a4c81f505fad26417abefd6c319c95f76bcd8bcaafb75e6c5e457d9ad86339a8eec06f2405429685291dcafaf4014a0f57d591065bf628487a29f4f3e9cb7e500b931a11dc244926ca207440c8059038afa700dc90e57d1931a49b44e891e2af9f53b40b591c4a77f1a349df56fda4ce49e487296fcaf9b0754079966caf975bec87f518f9106522291cc11924714506bcd96c32d5e450497997a1231d53c6b4992b929e15f26b878f4b299d5f1e7b794daaf5345bcab14f519ea2265ab93d6fb24ae291c95057bbaf765c9c9ad97a922e95c9eaac809b014e06d40d89726adc3127cb70572792fe263424a926f2e4e585abe2c50d1dbe441abe1c943087a23fabe0c87f0eda2142bdfd75d2a795eee05080a313164d7404d897f014e06c40da9559131a57d423f97bb13115ef6286893f0c3d4bae9758fc6af7721fc3b68f7caf73279c90d57b7922a241a741ce831cc63cf2bdac6dd2f67191c9a457b19fde5ceaaedce451c5e576abd7c37123995eb62a29790af5713e479f57a987360e6486d57a79dbe5cc2bd2c71b2eb15e8e9ad90a907a55e86b018cb0ad27372c2508dcca31b2fd48c6533fa67e5a4c7bd4eff9e0a3bfabcfc6930332260abcec4c124955e6e5df94ed178154964c18be717e65492bcbc98d08fe0aac8f1578b930a4744bc59796aebf2634baf926eae8f35fc68e9746af3306340c78f3caf2f1b844bf57959a425d8abc9d59f1b055e463b4876f1e755e3e4c6838d2f1b263424c928eaf17558cb7191d0af1303c42d255bd86aa56f2bb9c9810cae5dcabc3c91b12095e164c588d323e95de61aa9778af07262c1078f78af034bbcbbfd2ed229d435e4c38f3d0066435abbec98b041e5df2973c079054e4b9abbec47f242d4a3679c90db1fae4a32bbdc20f23fd5de60198276aeef4bd497d557b9316234cabd577597f606545fe5773979e2ff45ec95d6aee35abc4bf8b1d297a3ecabb7cf3b2b8e4962bb6c49923455daeb3488fe9f773eecb57caf52ab22bdab84cbdb17de5c22a76d4ed2d5e261283ac49920e95da642f8f6524f95b8e03d96e2aecf54cc65e576588fe0e3483089d124d955963f29564aec759649e657618ec21d9c79d575f93f643b2baec64f0ca23ceabadc9892202290492257599312217c84d54dd8eca5372abbd325044a55dababd32525115d5609f81451fe95066191883728315d4e4c58f3d041a4062ba8c225093e553aba7ccc521f2331aba6cfc7180a306aba5ccc52b62331aba4c2a51df95d1eb108d6eae8b52c4b0b4efda01a52fc18580711e7946768ce8efcae87143c02287a8ae83496c72092329f8f4af47e3514fa57a453a7e4d2bd1f914b0e95e92c29ebb4af47ae5141a57a4502978d2bd25e1463e95e918ea1e3143c3d455afab5e059c4c15419a8323cf2a91c97f013603c48d8573fae7e548c34690f0ae7f3cfca91868f21e15cf610b9242ae7746d4b9cc42308355cde4c281d920615cd6058804324395cce112917b1cb20f4ab98c87f220d54064c284bf2a015cbe91c972d9fae4082b95c9830dd217542a094eeabc725fc03d95e2ae5324fc47f572785521f8c4c4572582520f7ab91c30f1c760c12b90c97f00924fbab8fc50d0c355c7644b9648a9cf33d468792d7253a4b7c95b903f29ce417c8d391491b26360cacf96591a424c3cb8dd1951a0150e6604918d232e50e2b8cc89722e95c5e4c0912924f15c564bf80491ec1557e819908b2abd5c4ea2390c71e923c1ab88c987200a44bc27c93b0ae1f0fdc1fc8f3ca187430c450935b247559162829644a7c3548c4c05501930a54044de93e0ae1b2eac3228baca81b50344c0570b998a1f246635709980e2f3c9565707a922108c8f4558187f25602b0cd3d32c3217fa9d1d3a30dd225fab82c76f0a161e8aa48c4272922261ab81c85f0eb2215ab80c6472ab95bfe3008a090bfd5bf691d96fb8b8226029caceb11d6a4e52b7cc6c10d8e2662b7bc5050c5a187ab7ad01b24c95bce315862f1ff15bc64c58ff11e7e533c38c913124a556061fb9580addf260c0ed92051cae44faa6cd4d908765bb672c83dcadd753e48bb56e9813625fab73c98b1ef2108c72fce5f242d477eb3e91deadcb141c7ba56e383b644fa721ce4324095b86094959aadbf01bcb1356dd9ede4822b6dc90d1266242ab6cd15b23c15b5e2dc868d0c5248b2ad1c35d2b455b562e79208ada71db47c756d18892405ab67d0c3122a262ab66c07b06d60c12b65c95329ad5b264bf836d008a48740608f62ad8f1a4493452bd98525a0c61352dda5ba4af4b628ba2a57b4af45dc56c597562eb44e68b9aad87337466d82a90fc62622b60cd8b07d23632b5fc98b0b7e1c6cb5ed1e9148a4342b5dc59d0b463cfab5cc343069a0d144cb56b78c8e194c4c1898d092e0aac25e9066aa7f1b0ca9f56b5930e108c101921ea02f125c80b56b38ec6223c49c891312155ac64c59257145e47dab57c65313015ab62b285691e755aae26181430385)) (q (ReplayFast.packedGroup 6 0x4c52bb6d76d130556f6ade8986aecb5d944c653959d6e4e52a7ed4fd130958267529608ad4b0764b5254219c3250828a7d6830395538e3f094e2aff71924bfd52e981324ba2b93d72713155c06b808984a6530a8c9944e839c8e3a0ac72d8e5229d49361fe83ff1fc9485690a898aa9ef217ca7b510392fe551c8818996aa3325fcaa39518ab0b25fc0759584b17b2ccc59898bd27f95856053809d2c2a4932bf0d7e11b1963ce7f28f62b1e305bc0b89508aa6b54d48a75859b0b2362ac77c76d11fd63b636d8fc78c8e1af2900d13f1c724802b84cc0525d54f9e68793e6af9b5f344bf58cfb19e5c22954d2a91f8d63ae4c589130e364342c74c87727955f5639d97d4b1cf21ecc1c50a7a14e3f0ac72cbcf2a69638e42f876310ad6386447898ab1bf260c4b0854b0dd21754a774e359ee238d2c6ec8cd119253ba7a8d7e31ea24622bcec4c123da285cbce57df99a25f7ac6dd15b23d963667f29630b0871304c2158d7892a0acc4bf96cd04460dac03d976d02de05c48df91bb2a594f96acf93e4b1ab0e144c658d181de6342c69c5712cd163464c5838529ce4062c67d8bf18093e6e1138f9ab19b087479e548990fe5222b8fc6e92e3d62365998b31311a4ff2c43c373310d632e3ba87732ca563261af8996b18f141431058c590b621c442b58c39fca46c2c60c98d05665d7ac47d88f12fd62fe8cb8be6a26f142c85450839b1636348418405080644dac5ecf4f2d7562ee4c295b9201e028c8ac58b9ab2625fa739ce7312fd445e5fd911717f962de5fd8bfd2fdf0654bf758b5931a05ac260975eab2701ec0f49592a3232fec5fe95ab033206548c858b38eda6262c58cfad1b05610e1b38241308562be66287c3198d41d60b59074a42b484c4fd9214a28b3314663970b2289555e39b950eac075f7cb019556b15b32e4c4858abb1560274b0a58abaab2029c8e75803b00625fac54c85f0ec6213ab8fc5cf2e3d629e68a8d17063e0c9c4cb58a585423dec1874f5f9e4a3d7ac51c0fd2bb962867a68f3cb13f307c7e4589d9b165c3c6c6541986525062a95c4951e723f5ca95589b976a5f6ac4cc903148e23fac4bd5092661552e146954ab10f0ae4c43589580e20ca4183589380e6062aa71c53329c5593e7eb964f1e71624666797deb11f07a47c9588d9e9a5aeaac5c85f2b2e3e52c0fd81f2b16487ac45d2b1214d622671c8e471f2d538e32594e2b10f01dc18258858246468ac2cd8591b19620e346922cb103429c5ed50c3a186240ac3fc6e12cad61f685392acb0f70dacb4f897ea0ab331466390550fa22662c3cd6cf120561deb108d1d25e7345468b944728315e06bc092f2a5db4bb48a79875a5de5d2c9795873994e32e2a0cc83d283161c666797df19e96186acf8dbb30c161be67a8d6f30db3424b11586b98363f1ac34d0a717b62fbac33c30f2e465502c32c50f1eea25fac31c07b2ddd61866c18d93229253c2c2fc07b2375617610f9242ac9b59340e152aba556453ac2dc0ad00ee47929e3c95d278d616620184051e79615e889898ab0ab1b6ca3a57c99b165f246c65853ab2e5b4ac28c6290b7617f2c27cf9d25fe363a9ecc7bf27b161360389630b097010c04c931cad5b5ab479d85091eed612644d942ca207075c7b150fba1f6440ac23c5b924f15996b328f38b08b3d1cacb52e980624ba2c21c2b30696029c1a14e7380f6564aaedc97f253621dc8d88fe52bb639cc183584191fa57bc427583f90ee1db442b583d8d862602c1dc5d12ce960e642f876310b160de4a8894b133160d679d931b8a8e4c6a8c0c6e1230228a48e858338e36244c4a990d0a5e34bc48a092f32332326ac18d2ef25e560be3879572b05b029c04d95592c2e25fa78ac2b306964c8a78ccf191e2a426ac15c5f91da2577ac14cebd2151609e36591f0b04b260429b8eef28b1608e324864b1e756086412951ab03f261c1a5921eb03b1c6445b581bab2625fac0cc76312155f5679997d4b02f26341559764a27b26044a9913cb02b2fecbcf8bfc9ccb17448085031a062399484c5813ad864acc680919525f55b8eb718982b0231ca4a33580f998a4e0c663580d8e5a519ac05c2b306964d82ab4c75b2ad160262e79208ad2b2454b4a51aba35a3cfc28091aa9fbf0acc7ef51018e364402c03c6db0d796006c008980b00b223c99c5803aa8e3d82c00c9530b7e577abffd4ed02d6492abfec76d10fe2152bfdc5cf2e395fe64c6849526625fde8ac926eafeb142c7bb57f3aca6142c30d53158e264c52bf8cf9d29e15fbebcf8f3cafdb511c79e97eb9a2a0c8c68b57e992261d6c48557e7910a3d6aabccd151a2e511cabc90c6af0b262c38c97849ebf3c6c7af57d38a1e187aa3cc48b28f142d685a97d2afcb4bc497957e39a2a0c7c68b57e191ba238c4cc52b58a1a43da9a0c89b26813d7e3d48a0d0f5945163df8f3ea823263423b848724d9505e97d96c3210a33aa95ec68f0d1a4fb43de8f3eaccb3f5c89a505f8a1646928d3d1a720bd3a1e90f91851d0e5992bcdc43f29f15abe4c68477091649c2a73c47708f6265ab49d69329cd5b0eb6196af2f364af4a0b9411228a3d7c95a8d2aa5cb5a4c97254fbaf365abca7d53e5ad264f929e4d69327914bceb6192f2a2975e6cb5792bd22954aa6b57979b25514b3eb6192cea0e35b0c8385151ad5e) (q (ReplayFast.packedGroup 6 0x58cc8ad973b00ee606c4be573b828a4de422199792e7639acccc5841a6f2110c20d949113ba261c42f897d32be66444c18ea7308166664c3885f333158ce0a191eca207110c4c086c31316669448a89530b7e47048bd91e9130623d4323945f2c3151ee3238982b35326049bc99a926b60e344c589530b7e245486859a986ce0acc4c086c326f2110c9be99a90886260436182b326fa15b4cd3836726f2668ccd2841d12fa5184997968922fa43540e2819d28f65ebcb5c59a992fe0124cd4910305664df43618143249604fc0a1897f00920d9c42191ed12fa456cc05985b2c65440e9c8841b08420ee44be94ad013a0d14805926d0922440acd4c97f06ce26044c599a5122a254c2df917b270a47a4ac0897d00e203a4cd4598b92fe012422191c122f6518c24a898307565aa4cc5841b0296556473c897cb3530274b1859a78836050c92559a5931624544a985bf2d79668e2b691c113061b7435e56378ae258dacd0c63102b13ee693c85ff27a63ee2ccfc8952b2d51966bd904528c9667643d856d28c23df43279668acbb193cb2e52479fe63fc4923599b875e0f72c1acfdb306961068ae98a93082664acbcc14532f166664c3828b0eb21ee4a02d405130d48f631e916ab2eb25fcaa3899703ae589ab19c98700924de4221836d2c6639accc38a0932e958ce4c38f390ec6246c0a296332e6965d64c3844332ea410451d923cb32f260c0f4997eb32b05749065733892a5ccacc9c5730ae2565c7b2966924b166464bf804903d265dacc3d987130d663e36791ecb31b047cacc598b8836050cb0850b7a16e17eacc4d25f24d228ac4c1598785161d643dc923eac3f587c6c559858a963fc4399896110394d4ea4f9353299d53d6a7a8f3ab3071db4b125981892a536a8aec98714821f847b290b322b95ebe24897aeb2ff260c24b8129227d5c9624b9724b2fb1b0cbae924aabaf2f64aeb986ab1e73efc8dc989aa2af1b748ab572d89325cb273cc97f1cf263caabbc4952aed39e67388e7905155b7e4bf80e92dbd65ee08f83e7288165de4bf83731ce55be646788d10ada214c439888120ba5be4cbb573b84065ceccbcc13f1e7165de49191f0a66f011c99b597580920db43dc828ab25f2f3c5ec992f130159b64bf80e92cd951869258a1723d93ede0da8fb6a59332c496692c9198a331cb858cbd0f7e54cca309973980a3f22cb8d63d1315625ec4b8f38b2df4d6c47f5913aa66644a9a1d34313055dc64be8b0b2ee165b666997d8b2d733ac97a5969aefe465c4c05417a55e505acb3c98d070a1254810596393024a94cb15965a3163272cb1d1972efd430e86188feae5312fc4c6565bacb647ca89bc76d226e5ca2cb0c25130b9657e4c387590f3648fabd6ccb1231660c295ec7bb257943de36d897f0ada143487b97ad2f4d6576125980ab0af4d6cc2b4f519a2e0c9c7a8595b9d5a431ac2bc38530ad57665ec95d8abdb3fc431c916a9eb721e44af86eb1eb5500ea0195ecaba7026cae94fcb8a82418a81fd03f1f9564d63b18902a75f4ebc2829934b1cf15b4c73595980e242829f3ccf527cd5aae12d833f22b25aaaad0d2df19ea4f2468795a0b2af556404d93a2b2ab53b49375943a00a650aca9d0e52fa156261599588a553254cc1058bf8e76220ca8752eba5d662fc95459519f924b0aca7c50d1dbd6536113873b2d9956261b59588b04314dcc10594b9dd23c8c84d59499a3a3e7abd3c97f0dc221fcbd354ad813a52b2ca3d6871979651668f8f9ea52705c494959438a0a1ea29cdc9830b921a349cd55a79fae569aca0d0d92cc94ea641293a8b27f40149ed8505283d64f67808f3eb277285483159398ae2439ac9bd4ed21d964d67668620ab131264ac455d3aab2574ac99c5b721a1574eae98854b10b260c24c816f310964c632393bf24f164be7e198ce9f3352547cc96832036460ac96c5050f92507ac95c16f1ff964a60b88ffcb20725fc04b9902b24f191c9df866c9f733c047f84f739ee63ee2bd6c97f2f5a57b29cdd063142a4e6ac92d5d930d5648e59996bb1661648631986351331647e2878620b23b141c873591b8a6e150c92451e393fa478ac8cce89132d645e44a9314b22b3ebc9585913997a644666997dcb2170accc855171a2b245c2c87d3bf24c9643659993651661642e24a926eb2136244bef970b25de56acbbf59079ad24bf2c7bcc9b31ed6336c66927eb20b21dcb81590380ee4282c80c03f241563fe6878d20b1fb00f478358fb844e42f2c7cc07b2c615f9e4af97e6b1ef45348c598909fd705c47f551ddaf3e47744c1537192be4dc2c68c0e901da03acc68575990be5d64923ca11248d3fae4c181e91fd55d1eba38d8ea59f1ba42c194b10b9e186a7dacd8b2b0236329b3cbcf22813b162f98ec526cd55de7068e092aed5b2605282572d915a9e7088e0d2d4d5d5e0b98e0d2ead5a863af8eab2d4156fe7058e092b7d4b0e9618fb49ebb3d747da52c5a5864b127e0cf5d258940fe81f8fc09ee740fc7b957d9afb24b3ac7ad7d919f55f76bec8cf8a5bb4b74bee4fc998423f22bedcbb72fb55e2ebc58982abb721fcaed572fae5e2632946d4232519635ec6b89829e2b130478a5825b04a2622b45d68b13195a36b46898ca98b59a4a62532fa9da4cbac2dd85b12fd4f1e37593c6a30346044c253158fb2) (ReplayFast.packedGroup 6 0x48ec4c086c322e25a244bf80492d7e246cc6d968906e625fac6dd42b31b657dca494e5b930e108c8bb841b051a0a4c25f845723da456c72d55f79ed23e0442f8049088657dc179828b051a661c387959729463d147eb5905a476051409f8fd6a477260436196bf071a110c91d898708466414aac8fb7334d641691d89872bf25afc211917705260a34221838d337626043619689338e641491d89872bf25afc2119177071a66ec4c086c32d12671cb19915b1cde050c1478293051a25fc1c6837904f2490ccbc8e812dce11dc23d997500ea5c044c15905883612cc25f91ed22b6396c147897f0092539cc828fcd1cc2056c9979214b20b5b7cb8089829cb725fc02484431cb63cf4b6f97011305395672c8e5524293a064bf8fe51e7a01acb13523b93021b0cb44897f2476556404d91c4a477260436191712d1225fc02499c72d7e57e4221923b1d0248ec4c086c32d125afc1c695f91cdd3a06c6d8e8101da03bcc82949304320a2c73f8297061e1244a734e8192fe01241c684432856636c07680ef01ae396c7f2996104320a2c73f8e81061e485c24484911dd5524ecc889830d8625fc1c684431fca63b4a3195ef1272524ac82c7d73209396e73092111cb64cbe72a81589cdf25fc024985d1cdd48eeb44837312fd397e72f923ab2c31f5cc824e619cc239640ac5171ad1225fc1b6809d13021b0cc6d91712d1225fcb5f836d13021b0c1c680492bf26584737517185665afc1c684bd12fe0124afc94ad01860314bda999132c2260c8b89700a8574fbca1559278b72649ab44c56d2d1212fc4c086c324955a26b44856d2d7e0e3422189810d863f1ccd3932f1306108c4c3928331515a262b696bf071a110c25e82b313021b0c8be8fc72d12518499786bd2722260c86a915b28f20714bd783672d7145c60f09170b1b725fc024906931b63d8ac47cd6f28c942564c3875b2129671e4c086c3338e12fca30988eb38f25f44c085bf08865afc1c689150d8617e44a999c72af626040a1917d2afa15c487384432d7e0e3448a89810b7e1b0c9e98953270a39ac79f871923e222daabdc41b0846261c38d885f09ee1d8c91f957b27a63c94b0c8537324e66444c1557b916e439c299913ca3e34cf48f859c793021b0cb5f838d088615b4cd39681077657d2bdac09924395afe4c6839713162454b5f97b512fe01244c099c70c8e260c0f4997712f9671e4c5898112a616fc3618443270a4f4c7358f3f0e3247a452291f19302254c9c293d3299e45eab5fc98b122a5ed44bf804913025afc323898303d265dc4be56bf931626044a985bf1e42441436193852c315ed64c683972f693f1e36e8fc6af6b26042b697b5130647044c5888f13162454b5f91f113021b0c4c699c70ada5ed44c197ff1316254c8e0957b0b7e434488287132eba3d04b9091d1097e076494c99c327a6048c29b973f21fd5c8646888cf0da61b9cb9056bfa3e226044c58953131a671c2b697b513064704b5f89870d86110c35e99c128c21b4c25f96f926fe669a8f8c9810d862634ce3856d2f6a260cbff898b12a616fc3ef9283097e4744cbe86d30dce260c4c589151482262c8e0910523e2417443987751ef9671e4c684bd072e263415989810d864df4a309553130667162b697b4b3874f4cbc259c1931626044a986c3227a1fecaf0557b93161c64abd596185626582cdfc07932fd66f683892d0b377107c1489176aac300ccab0598780920dcccc359b98a6644f2cdbc6c30b7e17fa9dec1d1277966d629b9926a73f4e7c4c359b3a8de189acd8c98b130260042df89530a6e44147909618aba31ddc12195d110ad66be31685fcb35b089c9295397a72e261a85bc823216d66ae4a996be9cf3086c79e59998a96260a735c9810b7217fc7809278a0a316e4c98578593164cf48fb978520a15ceea7c90df23fd6106b0c91f6abf357e44c656bf93162494b5f5805acd2601273ecf3330095c867fb96f8b31704a4acc57298286130ca4c59a987ea0fbc4cb50b7903e3fc427c90b6a857636c8f255f9abf21ddc121825528560e344c0898712fa217c36199a9332215b4b9494ed0c9e194493e99a3250612fc8e8572984aa0e34121898710be1ddc93e94610fc65ca4aa959a993021b0cafc8e6d04aa090c4c3897d1306191c12c84430eee50accd4897f00920dcc737838d26f2217ca02998b01360784b8a97211ed201dc8e196a71fca39f48bd91290f3a4d0c3568f7cb3175c044c156a7822a045cb534e6f92fe58cccbc915b00ee606acd4c6470ada1b7435e542b930e217c4c086c326f2262c4a985bf124a5afca5c90d128564d6cc9891c113054ea63eb93a8b11f25fc02486c31f6e623cb808982abf357e44c099a90c8e260ccc8897cb35357e44bf8049335212fc4c086c31f6e623cb808982abf366a425f89810d86425a92cc22724b13f8e4c1849900f23f8cafc811d31123cf2cd1d0b31efa5da42c4935eb34b0634a7c547b90fe5e447be51039e7a3f34020828ab35326049bc99a926b60e344c589530b7e245486859a9b352260436193792206110ccd489810d864de4a3d99a5334653b49be95f51cde0ae41dc99790835668e2b686c3334e27741dc89873152492c99787e32cc151ee8e0947b3345440e4bf83732206662cc208145027e5cec7eb937cae7725fc1b980490d86))))) (q (q (q (ReplayFast.packedGroup 6 0x260cc9d926aa26b0adc89a4f35a2b63cd2b08d61113095186a308984afcf1bbcbf3531b8fb64c6ababce092ead5a8675296a09ed73dac68a58c9b1926292d0dc49f060d6866c759178b42f32743bf8c9ab42b456c36e913eb0bf617c4bf53e5931635ac9f258f9b1f225fad09c49f217d684610e8fe4aeb35d644c4506fa0de097412d833d066e10449965a0f843a04847f2506f867a0cdc3bb906f130e0934123893f218a4cb2d06c91b120544ae250912ab1ef63dc4c35a0b884638b2d04c9850d864df49255a07a9da1284937597db2fa2612d02d97d1309680e7a690aeb403527c79f5785922a5e12cffc1fd2e7967f649f9568b3f74f4c77f59f987ba271c1ec4e3b9c8e38ec9014e67a6f2496a7b5cd17288e3daac51d0fb0f4d5776aee98a301ee3c1a74ace951cce5772855d379215567de91a904d245e43944c59379122a4342bebc93f2fad50262e39408b3eb142c49f9034a90f0804a4357d5926e5f52c73c7d731cd67ce49b888f11fd67c6019921ab3df3f940c99546b3db15b4cf5c87f1ef967a649b95ef31dd679e78390bca39f474451491ce9d033a0448159e580be56b289dc2232515453e8a7913b039958d64c291592c6a4f8ab2fd65f1e71678e02f9292aef7261c211977ab3c3088494558b5931a0accc5a59df93064fb43239342b3bb364c6c1959f2cb2421469059b9b3722602cedc9890546080491759d9926e1db447f56ef9c22382c7eb849906095236494948c9ceb4394be85589a5360dac42856cd92fe02cc1b582b31306076cb66958900f6389c73a96ef1e79675e8dc989ab1172e6c5c591b931155bb6b7683d2b3ab10bc21c9546b3a7345c68a86c90d966746414882d1331567624b959cb39f25fc0778363236167368ca8cec9cb7396c79e59cb93163cf41059018b3931c4cacb555b8242556a82ed8cf30d54dfe94d887706153de64c582031ef1663679e8f07331940de43b9036adf3347cb1059c19ee24882b9fd01b282647aace1c98b041e5b9ab90cfe523e15866a25900ca3e325fcad28f3900863d82abdc12903d2062a7b1c50f0f454fa603593e8b2b325fc0749958a1c75d048715479a842063c0cb8996a1ab25fc4c1807b03d2640caad53fb8ba24fea77fd3851dfe3cfab5fd6bf13194cbebcf9420aa9f1264aa7505b930e1c6c4c3891320b54d969b2954723ad65d68138e8194922402737c9870eb25c427b6c98d092a4c9493a59c7b38e1f2c7b65135874644d2b19d35b22e241dab2ad5292ca950e65ec952517ea50e2cd3cf6f0baa44faa51c8770eda1cec3d1530792fa502c98359878546088c93f5273863201c40749272a927127c18856ad9e665ab2c67cfbb25762e8cc4d8bdb2546633c4c055f784460e64b7054f19b264524a7858db869252b28b8c915120159964618d7a9ea33d4468a52eba54e4baac26c97f01d261327f1cbe72a695f86bf08d8ab20b3ce498b9734b11325fc58e94bd1f89667664d97aca1eb57ec24a926cb1d74d6c1c298eaa6ab26243f09354a4770d3c4be55f9930214ccc00559b872e566a79acf690b0e4792794ce631cb2480ac81c983023a468aae8c07b21d53f1e8069236aadb55b44c3561390c2584acd1d7612c123ceac83d465320e3642b44d689072e2632b44c98d2d12090c4c08255130e25f43bb885f334649f4cc88983109e1b0c7ac8fc72ba2556432399030e1e501479499911306191c4bf8049253650ac7b485d50db64d0c8c38f35338d66aecd5898ab3475a2412a8243130e26044be86c304a609643f187df0fc2668cb4487df13021b0c323990331d9668e4c19991265a15b425f91d132fa3a8ccd159038ada640c2b6897f00925564acb942b1e8a57e2c81c37312fd398624a8225310e470a7e3d68904aa090c4c3897d10be1ddc221898d1f8e574493e929b12fe0124730973322f655dc1f291c31fca640ace3d3ed0f9a3db2730c9812d12094c121898704aa217c3bb8fc7109e55644be95d1253649f473089830d86262c2df8953124a4e5ca5c99309f8f2604361968908861f5c8e09577092a08944c191c3310e25fc2b68fc6acb7261c492965aabf301dc8e14e6192fe0124221812920e656140f49179092e39dc074981b1cc23cf2b5fc49720415a26b44898c9cb73c1c10d83dc9cc301d4cbc8e60a9ef1d64a7b5161930604a48b0568992fa5a2472d89810c8e66444c14e5b9cb65a24a7696bf071a57e422199c70fc615b415989810d86191c3278651130648ec4c399bb084645dc20d9669051e0a4c14684b3097e12ac22e981f23a200c48ad8fd7024643d291dc85f216649f2ce3d68929da5afc1c695f913021b0c3238651338e260c2b6937d097a12fc255923b130e66ec2119177333a47441478293051a456c24c90f5023a3f3403998892409396e09f81451fae5a2472d9905130e57e4b5f842322ee0a34149813f02860514b4494ed071a15b44c086c30c8e47448ad8fe302865a244c086512cca5afcb448981071a12f49be56658d8666727f1cfe32cc9396e4c086473322260ace3c647130612cc2499954b20b04fc0a28fd702865a24b5f9905247626043239991130548ee1c6856d23a226043278651334612f49be59058d862602b44c97d2d1225fc4c086c3320a556404d924ab20b641491d89810d865a24ce396bf071a57e42218e5b320a) (ReplayFast.packedGroup 6 0x1f8c159927cb5cf25fcadd9630b5cb263425f816b028e05242099298b29b0accca65ae3839e07744cb56bdad7a262ad70c98d097a6302d05da0b130d427e4c286e1213d6b7e356884ca13726243eb909aaaef1124abb54a1927e1db448154c5931a12541c29052b54f090cd534ea59d4a25fc37494c510f65282d6ec72b0e1a5dbad6dc93f31656b66374854b29dd6b5e5f98c08b5ab263424a82a524e95aee47588f1133148a68739170b5a71b643798998ad1b26341528f6cb5a326344c2897d0142028cd68898d130a5a340b9897d0142028c992849535a64192d68c98b092a2634992905313096b4e4c68985097e24fc3b69898adaf1724b6b568d930a25f44c680a101463f3cb46898512fa436c7a380a3131a3f3caac809b12fe028499289bd35a63da42a585452a564a6c24a8f6d0446414ca639ad11316260416482c52662632cbfd9653298a141c7b891d7245204048068f4d2dda5aec4a1827f2e0a3c5caf85ad392fe1ba4a01568d930605acd1e849713165a3449f876d3131643e4c08717114a643ad68c98d092a3db416394c6b59f32c48c598aca9a3263415294d0b59b26340b59ab49c8f026c8eb4e399c72391c1855acb927e595ad64d7bb12f96b1e36786bcb58b260c24c96e2b5872454483581992266062833d06713196b064c6849520c96afe4c6955313de4192999c21f26656af6832926f13121f8cb815abb9fbe2632d5cd7bb12f96ade76187acb00b24e4c025ab5931a125c83251f98e2e3cfa8fec28d23f94d663b69358a3eb47d450f91f8b5672144521884eb3a3674468b5ab1926e63bad57c76d1ef96ab6bdd897cb5575dd4c5e5aa9927223fabd3c50d2f4d69ae48d9a6a9fff11fc7ff5aa78846537aaa2c1152a896a962119498b547108c221841aa0771d6481d523da6620ebc9fc4e658c9e2274732565dacba260280ad01524796a860ff973cb53f1944b345a9d8eda67b291cc11524716a6e3ba8f76b53324948f459b993021b0ccdc55bbab760fb41f99546b52f3da403d897f0dc215b4a015a959d423a8cd49d79110ee1e8a765d6b32e6551264c4847f289163ee3d5900731f5474e76f91d31d963cfacdfd9bf13056a462df85f8b51f071c0e15a8d82420f6ad45da6f2efd623e65c9909b12264246635a6fb02a69ba836d06d311d53c66c192e129e147f610491fcb51310bc1f099f8b50f16742d193d4b50b0274aac884cb50725fc4419156b5033ba484d88351e7d69fe21d839722f569f6152900d062169ee370915b0db63e4c4c15a79ac7a3ce47eb925f840661727ffc4951ffd419e24a90669ddb25fc2868eecb40f418cd03925eb4ef3cfca378ec30c4169d6053897cb4e704948175a71832a49e2b2dc4f72cb569be8cb95ab13063d24bba8f3ca6bf262c44795e0a1673a84859935e9fd314043168fe8b4db5eaca1d58838b72620ac8dd3bf1fe2646c79f582f913660bad35c7631d0169a62a188251039601e36195ef300d595605180312ca9699ed3387751d01699e8548906b07b2614a76983d28c13a6e4bf850d11061ba42a591d49d3b3a7474d919b2f5d699649c8906a49b4934aa355d982d626045e795d8b2333a3cc8c5251838e4942d31d4ed1ff569868739338b4bf4efcc9d5a5d927e5bdaa1dd46f2875696e4c585bf122a68fcc205a5983b639cad2bc87734ab1f5cc715033a2b61b6c81953a5a74a4012d29c4a120c969469df8980b49f24fcd2554bf892a0a94a5f5a4d931a45648305a4ba1ce5fa2d24c93112764fb2cc6c383087a518c4bf90bf331a3f94d23c03d1ec16916872926cb48369044c651b386ea46cad21c4330882265ad20c397097e096c12e9159321542ae3188f8ca83b1edca0e59f79312261c48a8f711e96018ccfb922f0b7a42aa73ac2ab097a39d2a3fc38328fd68fe4c585bf122a3c82d1ec98d08fe0e14b5f5a3b92fa493c9108f712cf968e624b83852bcd41ae3b6906aacff2454b3f5a37927246b2c70d6cf1d02242c21198e0a79313d427f8f76b3bb33d468792d7253a4b7ccee93c8b33325fc8ad81d933324762d1ac93711fd6426c4899090f7e3312d19c9430f454d8e8ad81e126c568c6b109a2fa10a3472a5ac2a1296952862a594a0af2b456c0f091ceae174b5c94e92df19d62624b4992b7312240fcb8591a7218e5e52c8bc76b322d478e4c691e321d968b61128373062168ae38a8798b1b70aacc6d5a2983d201240ac5a2786d24732d12c2252609688e0b781712385622e7dd988ab4430894d0d5241a4824de490f59239d6a3acca5e992312fd687e2dd88f7116d4eee287850d27764792d0ed2dd17163ef2bc4c97f2f1225f2c67d5590aed5cee121973aaf175844bc552eba5d626029fdcea327f5491e9238988b12f3e24c4b56ab84ba5aaa7d5cfab319d59567059654b14b260c09092071cc65102c82d979320941767d5905cb2873abcca1572dae5a2632c98d93113015856aac9614afab3a84bea526b927e241acddc243337553de3eb94f6ad4f3824b535157a2ae25fac2bc39730ad64a6c94898cb25764ac4c65821b0422622c85d90b13194aa69548988aba7029cae9582f8fb260babd2d7a5131154be1cf816f2a5d41964c6906524dd57a6af48982a39f473c4c259e3855e678acf0c23f33c14fa604b93e8a4e7018c939547d857205d4050947cb277)) (q (ReplayFast.packedGroup 6 0x5a1c65f5533aa664b1abb9d533197d3f266038fc8b0d7301cc3552eb97e6302ad0eda1d17b93a76d0e8bdea9cb6874a7252dda5ba2f72d88d2dd17bd3f0e96e94e4a9f753ec7e152ada9f64ab27dfd4fb17b53eee7dd8fbea5773eec95d4faf9f5e3efab9dd73b130d6dee4929b7ab5bb6b7479d590f9146643ad8cce0f3631601e3239806b6bb383cdae5737ae6e2612d8fdb1f13196026c1198089d573aacd88594d89326532794c9831e526a32d51c24335456a961c19aa49d2f3a5c74e5a81b5022622d3cd01d34f13eae7d592eaa7f73aac9fd5573913655ca880d1011311427e84f8984b6670954d99564d82ea5932b21c98300f6590ada1c241368545be092916e9fbf3f7c4c65aef85426bbaaa5d54b130d497e11f925e9fff0a947ff51b383ca46cad2cda5912fd66660f09998b07b05acc1e5655848a5952859cea32165650e7569942a14b42944bf5b4b8a866d2aca8c0af049e052485a59d7931a12640b882b921d96db6876898cb05f1d84c1759bbb376261ab53c13d2d4d4f8675793e0b6cf65844c457a7af4e25fac19c5bf306563ce5858fbb25764b745c598f336ce6db47dd92bb25ba2e2cc798bdf36ce1b0cdb88c9d33ae191c328864f17ce5494ca8977312365d842fc87812be66dc464e86c333ae191c5f38fbb171663cc95d92dd36ce2f7ca9299512ee66d944c686af36ea610c81d5b6d92fe2c74a5e94fb36da64bcca85b758f161e242fc59d78dc215b49b65b6596166d943619096b6cb30447dd92bb25ba6d94ceb9b750c8e5572dbfc4f90f161e1c9235b7d92fe2c74a5e92a2b6f716fc99e871b12a622da7f9cfe11fe56dd6db39b74b2bb12f4cae5a918d866a42a10cba32372626aac9c36b2b2538ee71d9420abe724fcaf95b25a5826c92dbacf5d36ea627ad9edb3d18266d9c5ef8f5d313e2f3ca1c5b79b13e3d72d92db251eb96dde3b18900b6eb2f7ca925b71b6e24b747dd92bab6e353945e78bdd25824b14db89438b6e700c40a09735849a5cd2db8cfbb171663cadb7cfaf25756db65ef8bdb23195aa609496a8b6d7260c5f2919735ad6da61059176b6cf53945ef92c0b6cb25fc58e94bd22a14cce1519332ac5f262c48a962eafab5f547998937215223fadb1ce1b1c3a385c25089611cb54b2e1c192cab6c359a44855b5f86424862daed32526616d6e24a998cb2d34a9ccb4599db33a261a9f2ccb11972580ab07cd6b25a64a74b0793e4a36b27e4daa91b4aae71dacab95b598ae2565cb349572b6af2504b7b91ad1e7d3f8e4c589871312083c15590e2a1a71ddc80e90d3130d65a6cb48fe2b6ab261c10795bcb6a7260436185b924f23c0430051cd86f210fc8e65b519fee3fe442b59df8d9e677aab3c5810afe1e8aacac989062a56528f7c98723de467c9bc9566ae1b4bdcb4d544fa89e5c34a035aef86926bba83dc03d210150664c48f4d1c2a3cfca0c907aa1ab25fc1b590d4b69f1b2492e5b4d92fe026c0ed96de9e0b25fc04d9584a203254c8804ef99df23c148314fc793120a947e3509f8ada427aa16cf710bf13c464be95a51fca018cb285aab89f217eaa06d471248d5fdebfb898caa6b5dfca9a940d355568be676898925ee68bad63c6470d7e6b1a98ac891262a3c44a165ab7b56e1e8ac9fc759327d6d2e29b868f104a4922d6cdad91305666eccd9242b693260429b9800ac07580cc4853a1a742652a717c98d056612f49364e299c5238bc8395b47931a12aca6855fbabf62632b23c98d0566591ac04cf3b0b666022da2c8951302439c977d75d33715f7ec4897df2f424bbada1c34b29596d061bc844523995b4611096d0ac9b383c70684c12c996cfe4479114a7ab261c49293d4b67b4b747dd92bab677092c25e841ab673089c39b96e0b66f3dbc2ea9981872e6602d9ac12107ce0f5ab31d66329b56cce2619550b6635bdc5109644b65f249427b85f8b65b5a0c36191e0b15725fc1b598ab30994f8675b93e0b65734544198d16a9e3567ca7850dd9306125c86e5b2983d64732a61c775298552263b69488b5fb1db4d7e5b27973646e4d7d5b25a872627ad91cbcf28713c0e7818ef90c415cdea949736b64341bcc0550eda1da27fc81058fd92fe0f941f38fe506d63d84aaa98fcb63f4cac7fd5aeba7da6bac9b85b1d885e10e44cb5b1ba53621fcc0d5b19887a598c11183deb62f4394afa588bb1164ab2bd7c44d2f5d6c564c180731c724812d4ac939121538467088e0b131a0e747ec516f9ede45bc30d4f6bb61e4caabb7c7392edd680ed018f6aae0b1cec4a09704b3a3674468a4eb99d726a52965c21b07ca67e2cf2c2a51e724564cf252c7a58e4b2cbd08cbcae931254ba45b13979e50e2d88c87f0e6e5e443d1569f92825a7ad87c37300f6087cb7752b19f764ac2d86c75b27b56c2e4c4806306560d449175b0990e64fb2d08d5bb2baa42f408f9a10b60f6b544c45b059fca56ec10e90bcb60703a403880e6b6030aac7785aff93161c5c46991f4abaf260c5f3816b179e3044aeb55d9930a304caec986ab5fb522449f8f172be56bee5d1989ab5f33d94b815af7b13e3f24aec8c10a3eb47d44c55af593123dec91b5863b0c6260ad79c6730cea186ad54d66921526aa2d78c24924853f7e25e8fdea05b40b44c2554587125512d77d06f26c16bb64c3824f2b796bae36f93ecb5d3) (q (ReplayFast.packedGroup 6 0x25fca898ca72ec2508c9f2918b127e33d4c888d0f25ae3e7cd1086c310be1f5cdbf94f7327e3ab429b8825281a428c3c29597213a17e27cfcd01261e602c68492db1a524b7cb2c959f1236360c6c997f128ca35bcb108d1d295e431a8a6c98b284605148dc898b029230445c58b9b16164ac47de9b2731022f3c853986b36224634c4f8c9b194a5d84a688ceb130a260436194e525824b0cb438e45212e544c8a697dd2fbe33d468792d712fa25fca5e8b1d2e022f9cd10885f1b7641146bd8d6b19625eb43ac918b25ee5c346918f9f25b6246cacf92df378a4e7c6c18eb5218e364cad597f1256641b2a57c4f9295d6f164c3891b1cdd6f0e94d9584a59710ec9655bc1852a4d5addfd29b06d65c0added1951a0234228c0c9850ada4602875d15b0db64812a51c9372945560e94d887f10ee560c87555d1b53a614c7be897f25365742dddd3c91e7d6e4e1c290beac9f122423c92749c836dac5e89438aee73294bb95b958a1e6e52a89c97d12fe52f45858b1d182246e45c5898131ca5c045f35a99b532262ad51c38d35456b9618389ef0619390e8ad86db1c86589a9cac97f03c25c52c3fc38d251d6a3e2579a8eb60f43944a99b06b66b678cc428f38a92725fc1b598d8b4431b0ca3850f78496602c87b4f8982ea549ad38c3e734e216fc90856cd930605ac4bf96cd03b60dacd8a4fe3930e262c4c4847f068e3f8aa86ce0926564a5abe6d1b931c96a26653914ca613093c0a29aa4addf3fbcd525a2f8fc649bab86d70d345d47f68fe8986b04f24944a78865304d6d9e49a96a2a867261404d9432b33743948f15023930a408c4e591e0a37f12748d956059b1623cc6c6574fae9e5812722d96d2f425f62dd9c9871e7a3f34dd1c34b3745536e03d9a2cb76f46e4c3e4e61b2225f74bd0d7a1197138a64bf836d2b09688e8b8898aa29f595479c4e2792fe01ec7134e6992fe01147c95b69930e0a34db44e3d9c7a39a48a75673b542549a8a7d14f2ce545feb4186c321316ee64c684993169508ea119bb9044a0e0cdcc843b093e263425f816b24e20ea48bf53058292534aa11c22508766ee4129825928464c12ddcc3830876689424f8985131a6ee43bb824304b20954d118987251e4a644c48e2912fe65847305bb9b7720dccddb897e9c5321fc2b69b88b77308941c19b9937723c1c21d8e290706261424f96a929b63dbcdd9822508760e0cdcc9bb91e0e2634d12849f007e01ec1458293130e39144c68383237e38bc159999a9c8b39149949b672ddd3916ad2897cb76725fc3709aca9c536edc4bf8e292a6300fc1455bb7930a127cb54838329b63dbc3709acab76b05acbc7564192fe02c4b205bb9b7726ed4ddb897f2a6202744be5531b76e25fca989bb31c8a0d9c8378073070610ec1129309344a6a24be690a12a1a01142588f892d7225f2dd9dbb9376e0d9cdd98073093e10ec1c19a25044a68841888f890676524cddb807306ce089424f831107060ce421d833b344a3e24d1096a937722614d9a9bb329b63dbc80d8e3d30fe1f5c7a5885f12fa639c9ca955528de6b92c3fc987354e3884839893f30fd524ea498985212e639cb419512a92725fc022995912f9544ea898986b5cb456c7c65bb9b76e127cc5a5bb792fa6eccddb87d7366a01cc21d8383344a08944c69bb9131a1f5c1c19b4d35ca12fc43d9aa731c6261addcdbb512fe0dcc0749bb91fae524ca228e4113024a4c8e19a792c9e261c9bc9758b76f10ec1c19a2500e66edc4bf837334423914dc9898cb77325fc1b9804520e602644be5b9392fe6e4c0229073013225f2ddbc49f044a0e0cdcc843b344a2634dda9ae5097e05ac94c927104b20ea4dd85bb5930a1b842b691cf130145fe4c69ae537616cd61c1849f044a6cd4039917f1c2608941b99a7d131945fe8bf897eb76701cc7098383093e0894d9a89893766262424f917eb76725fc1b99a7d131945fe1c1928f298a53b48bf5bb1897e0e3420d5305931a0e5c25f930525316ebe0b5898cb75b23ec47c906ab75757ec83356c5adf616fc4c5847f2f05691e4bf80eb348d5f6e79988fe9f773eecc4d97db2d8a4ac2b49cceb131235ecb49586b979e2604ba6986b232e2f9cc3e52edb4de4bb2dd4d75f24de262c9ad9114aabb191caae5ba79cd64e14c0ecf3f267a6072dd2cfcd374700cc9ab5ba1a2b61b847395b9f97163ebadcecb8b25596e6e79e815f2dfd6e6621d99f89f475a0c7d190fea81f2494a075b979312254c922599793064cacccb5b958092186ab2dd65b130d621e24a8225310d57b641199212bd943760b790dcadfb3a84bc896fcb5232494d485591a4da260487285bf2b2141069bc8269130e13dc8205b939fae5d428d4d1a928dd6e46d889524b71f07540c7806f24096e367a09a04b59b263425f9accb7174ac4c3e5b2986ea6ca2dc4c4bd1ef96a4627b9a90b70f4a6c43b97489f2301247c852bda57a4efadc2c71b10be48fadc1c8770fce2072dc0c8770fce2132c97d29b2a5564fe43b993ea423483c4ee9210aa835df472f9540a0772fbccb954a98eda52a2bd3c97f0ada5e9a7d7cfaf31365f6cb629914b6eb6dbcd935b259f4a6c92dbccfc336224b04db59b78b6cb3f0cd8892c12a4a6de28a8db6f22a15f7666a97dcb1eb3354c7a57d999aa5f62963ccd331e95a1eb4392c6aec3) (ReplayFast.packedGroup 6 0x565c7be887127da49e2df6d7011305583eb439beb2c1d63f636186472c2a262c1c2849537261db4ce291ed249662ac4bf915b0dbe211cd2398fd1e7a42f408f9463044e4e9c4a18447299a1e8cd5b87ad1232143c95e8f6124f203bc07696fb29ce4842a96c64732731b0c925957d327245d2b26c49506d60784b2680713606010ca965beb9962651c9a55217acaa26241aa82a534f25a9ca2458f1b1e23f8aa49c97f013a524aa2bc3a728ad4d760a0952926ba50ba812c98b28c6409490b5be98eda6312df3c49f02524e9cd098fe533de111ca315a33844e68cad39c38934e56f961c2917ab7c75dfcb014e1bb7263cf2b01cca71972580ab49c03d28c63cf2b07d0712c1d62b6cb297e4b31f1afccc752c999623404964976720e23294c569692a04b5234a664e5d9cba40929f0cbfd27c22fea70ece1d1c365d3adf0cead1d5e4512defceb51d6e451270ace131c2a5d3ade5c38537266f2adeed99113054d2ec8899651cc166e64a986c30b7e66e49c2934ab70b6e144c35bdba6e63cd47d45bd9931233b48429776b7af245436185bf37896f56a7695590362492ade5c97f35ca518c7f29bcb1ec2456c8f6508fa11e4992d89db1136266bdaad0d0711cc24b4c94e95a0b68b6d14af04f97854a40347cb4fcb8d1e3f2adbdd5c3229d584e36289112c253fb67f695a6aa6b2c2c958897d30fa54d29a5d34b36f547e687296bd292a4e148fc5bc9ab8e6f22de9c57126916f462b89b80a703223c9c05253a00a494a897d45f30025254400912ea69f533c9a75065a6b64192de7d59729ed610636185bf270a6102d03c541340d3c86b588f211dfd649e7578eb7324d6f361c29755367710f42119b3ab083262c48a85bf347e6102727ce4f2ead6f2e4bf81e1355a3d82ac9d59312fd6f26b3b8f3ab78f5f7c67a5373930625849b9506da9da5e5a8a6cbe722996e8e4c3824105266e8abc2c98b111e5e12a1ed29b10fe50f29cfd213232e65cade2c60f0bfd42763b68937218a5e32909d8812425428e4bf809d20fd38ce4bf836d284a02b4719569bb12263d2719ce3323c9399e49b90a91215522e129948aa3eb47d48728e66b5735564d5c924aa81b65ec72d57f1979e50e29ecd5152f013f2687b8fbf17dd484e5f38bef24263f2294ad295215d64b6107847f2e8164264c4835500be496aa79d94729e543de8dc986aa5db4394b7d9210b2332f9cc8c4e61994a3982c0ac38532a6499abedc9372fb560d62849834aae71f64ab9514db1024532853d881214d4a5631e99d0ad53127cb544e7d926e39f2be5c495070a49b2730d7611cc13bbe2dc96feb2332f3c9da9918a4272f3cc3e5919a37261aaceec98919da6772dd0c931121e240a96cc2e105d247928c2c49522425fdadc6cdbb2c1e53446758e60abd724dcaf559339316254c3f08f6521ce64ca711c98d092a0e5c9364e218dba48027cfcfef083548ce4c4820f08fe48ca92dc989041e11fc92d597192a665c4ca9556d8dbe1b3cc1b53fb8b664fea712c3e7070a048424b83d6b5cb6ab4aac924aa0ff25fc03780e920fd39ee4c086470d2649e2738ce711cf66b9283dd3110692215a70bce171c2a25fc7f2809d20f5387e64e91b9228153c64c594f11c3e3894ab6898913023e7c0a489851e8238843f08f65215260ea710c76d082e3d040a48145130226247128e1f1c4226344c58f9f29e2103c4be918112fe261436197011306261c211838d1c461264d949b8d26f2487c8c2981f26224b641ae95ef20e66e848f680ed29da5d74b578fe1301a6464dab92130a6e3bbcbe55b8d93023e7c0a48985371a57bc94a983b2b2d6e36dc6889b252955b6ab6897caeeb60c4bba98152e9d39fe68a8d17288e39fc41e883725d95e06d379780b4e33974d3854f1930205247cf8f4129e1605e25e9816a9e32614361956b29e257bc328924aa9e342a4ab5530d8cba197c98657ddaa4a50e4b808bd0a9e76444a7997dca5af46e4c4092d69f3f3e7c4c58989082e534296bd1b918222604b808be7229b2fbcc354f9f882e2e2c0a28149131a387c7128f9f029245344c1970113013e7e7cf92d6ad2735ec96396931a1a42149698d21253a5964a784f9f9f7a6c9cd8891b917362c2c9589881231a53949608c11313e4b0c64e953312fa262cab68ceb20e2261c1c689851f3e24fc658976721ee6424b808980b21334a465891950fae32749588dbb131641146bd8d6b17ce2fbc4c08bcf30d661f46528cb92fba64249698cf5253a343c96f8d212cb26a743b6983f2b3e25fc58e93111b0652f49ab8d93325a4f64bf895ab28ca45046b7970d2c414b5e4be898b2ada33ac4c38c9d071a261449f8f9f196243dc6088b8b1f7a6c9cd8891b917364ac4c40918d313e5d9c68094e525824b0ca9990711b76262c8228d7b1ad6261469492d72e02260296bcbe717de26045e7986b30fa329465c97dd3212343467a92d7261e342494e965925be567c6c18d93353a5fc4a8994651ade588468e940d2d3543dec05990b21ee25fcc1e8982a81b345468b944736ff60c441e974a9f3f262ca1189832e02260284bc93f327d45365c58fbd028a6c9cd8891b917364ac4c40918d29ca4b040a48c11313e4b0c4c5898d1c4a2f3c853986b2d0e5344675914d20e2262c6758981130a6884361897d1b7641146bd8d6b212e)))) (q (q (ReplayFast.packedGroup 6 0x62147eb94bb363558be091950d0316520eb7d8e7ab76f6edcbbf50b3a166520a9d0cca5359d399e3ac924b0ae2399ad3ac2b92bf669d2c99c98713164d544c4871b12a6217c48990e732664e82d64c86b1d7d6b0e94d9abc9d2726341529086ac672c2ccb15117a22e5dfa733c91b1ccd6f76be7978e9f233e444bf5bedb7da6f744be898d2c6626347499ac335913a4e4c18e93332158ceb19849508921b0c32398ed338a15c42b9897f00921db4de5962eac67260ccc891c10ada54f4b19864f353d6f76df6897d0d865c048169bdcb587223c49c9ac2a72b5954d3c5ac9931669ac4c398433592191c75399c512fe4e54024837303c203acc0d8f6900ee595490b963d34f23e04b5396691fca5c2c7408f4f04165b3c487893911fe226caf7937b1efa1b7c43889810c8e26049f686c31f4e49e429985370b726eecb1f59a5b34a3f32c5acb8b25615c66439885d10a14c3e680930f2f423432990cd0125aa4b44686908519d63982bd0d2c72f4263d2c90d0f336566482b42c98d095a11ecbe55103ae66440adf6dbed2d0a4c84749897d2d0a25fc04d9bed00f61b0c9908937131a05ac0ec84992e32262cc5a876d1d0263bccf4909d2e1657acdd0889b13123df494d887d10e26c6c8dd850f3206191c9f697b30cee3e048548f770bea49e2749c98d02d61264b8c898b316a6a7484e8988a2eb0acc1529a9d13114c864c69685264213048ba9a9d13125314d6d898aa2eb25f44c69bed09325a140b59321025225fcb71807b2af61a4c8ba898b070a4e9cdc981b5095e12dc0ec9a47339e3a4c0da86c3131a05ac24c897f00f655ec09496e3036612bc26082a508c2115c4c49bef13166f9c8498e7b2df65cba749ce932f32265a8bac6c30c8e16fc8ba935b360e4472749ce930326065cc66532192fa6fb4b429321131a05ac0ec99c5352e65fa990dbed131a5a140b597bb025212644bf807b0eda55ec990898d02d612644bf807b2af604a4b7197bb03b2691c3618e1136424094df7917520ca2622812c98b204a0e14baf8e7b2bea0ae4b7d847b25126f9c8f85321930e246c99094cd26b6405c73b91792aa60bbc7318fe52bc55a16b42898712365282b42c6c337da5a144c499393142575c361898d28c260f432786511cfa5f6c4c5935b2f19575e4be8937131a262424c897f03d21db4d9f98e111fe262c9ad847f041e4a3c72f8fc729da3edcd235719911e45d2c50dbed131a5a144c482a50d8625f4c509461307a193c3289a3d1e6656444c558a192fe07a43b698a12ab2691c81291752e322254acb502593120d54152898b08fe083cc96838528923c1c8125939ad0a2624a68898b131a0a94c9c95d70c8e5e02b42d68535b6262ab42c97d2d0a2634df6812912fa1b0c8d1952d205a635a8d1c98d070a6fb424c9b9312fa468c3619a9d12fe07a403d98a12ab2691cb80988527125414a76817108b25fbcd3892791fca16ccc2291f0ad0b26348d1893720521b0cdf684990eda5a147409ab133d24314b8595eb29da1944323889b23a242a48ad8f4132060acc837834b06820cd493b90d5362a439443f96ad0dce1b4c2849007253e17d49ab95b12a0e4e0ac81c499353a3df44bf929b00f66214c8198b9240a3f5c01e8e392ba23cf2a96c98d2a5a63f28d1d1a313162634a969781353a0accaebc76d0ada45c49ad9a08af0325fc9c494ed3271468e361898d37da12648d1978112fe6a74c6094ed2d09468e4c69bed0932468cd4e983d3181468e95d9bed131a0e145e792dd29a233ac0948499372625f4c7986c3182236ec6cd8d0112fe2c740f4807b36421db4dcf8d292872627cb80988523465414a769bd502e255f4c9c9a472c2a62dcbf795d724f2583c2d98d17302a3454a2382db33cd60567b298150fea215abc0c9370d861db4b429ab1218a1944323937d215262147a08fd6b11f2f9c6588d01229a61f4652988f197263d4686930e9cff32744c38cb11a2a345cbf58e7f106e3314bc05591927e6262c50d7ff2c224e22b26cf7d0ae66be2ac5d8492b1569d6b819615a5366c6c021952aae1724647405685b3d2492a8c2c98d09820acc1c29184b2436484b425bedb7da260c3b68937300e23fadf6dbed2e165314d6d898aae172634df6970b09822624b0a89871306191cd3a898b05665f2c872945f12361d6c24a98c1035e06840d59aad3726393c4be99c5130e25fcd23885f2c9a6284b8850518d863abc75b9050ac2b260cdf6970b131a2624d3a898b056613041c2918512fa6dccce2897eb4eb263426082b30d86125432385bf122a254cd3a89532c2969d64c3875b0e3669d4c759001321656444be81a13692525480d93d522e65152b0ac5bf131a0acc24a84c11c9e1b0c323897d2c2a4b2478a9b73048e54248ac8feca59367144bf570bb7da5c2ca629adb13155c2edf68983338a25fc0f0876d0d86263424a898937de262cdc98385355a25f4b858983338a2c74db7897d16166e7cd889b6b12fe52f4c79898937de262c8228d6b1a52465c5f28dbb1b362f3c5ec8bef20563274964970917164ab2b85da47130e246c42f94cd28c63cf47a597111d5e3adc2dc9930a59333ac8cb99732a6641c44c486c31af632c46809beb259232946869bdf37c232e4c9885b92e156fbe3b69ba10d86191c2df98b32c2645d4b8c893b112a) (ReplayFast.packedGroup 6 0x343c69096592b3e4b946b796212e1a534467559dda31632c4bb3996d1af6262c8228d6b1b763294d6797a133ba4654ad094d119d56fb6df69301072e2632d94c987041e6bb2980d30136526fb44c68495375a5b84a0d9b29360e16fc361988537da191c98c89892d1224549e9984132626f5c47d91310e3252dcd6156e193060764aa981292dc205ac179913ea633191cd94897d2f76506cd8385bf26026b04b9f81a126320d547c5953ea6334c04d9486470d86506c2df9b07270a5254d6081a112fa5cfcbdd8987124a16fc361953f27a6515498c93aab75b660ca0d51bb918a1ea2d52d333229d6b0e3d28a3d0f5158964479840a6036ca4df684bf13194a069409300b10b62144c19bed2c4a10f4d61941b3652050c4c68495354a506c8dd89890c8e1b0c2df971737da1d6c48989890e364d5442f8799375a13dcd255aa5930e4c24d5282492fee45649448fd6b74f4f4cdd35885b65246ec4c49bb9353a6212b12d41b0eda5892d61db2937da12fc4c651bba98a6ca2944da73076e4a22d81c37300926c0ab17d1591ffd506ed94898b37da2634a0d9bb537722624d4e9885b65226340b59bed097e6ab4dda95533772262424c897d028607640e181c52bea11ec15c82b72d5e25fc03d99cf348646fc7759bb1310a5a0cdf69b29097e05ac24c8fe103b2191c9ff945f36b658bc7f75885b10a4a647f791bb3586261adadc98712364deacc6c9870eb6388cac5d71121ca517ac61c91b28be5c42a0dc983338a6ca44c5941b298a2622737c98923e2081491b82e105d258c2a0ddb2912fe07844be9bed131a12fc4c59aad0286506c737984b087a1254a4c824922b25fdcafa8fd92a8a0494bab83b107be087417982ef318556b64bf95ad00ee02fc8d84e6f9316260c4be8e6f37da6ca4828897f03c22634d568987092a246cac5937b1e966632ac5c98720a2191c48d8ea72b164dec8ae945ea837262c4c1897d1cde6fb4d949051355a25fc0f086c3131a1db432384232922506c4c3937b1e963ad4a2f99310b664574ac59b5aa2bb1fb48ae4e6fb7da6ca44c684bf028639bca4c9bed131a25fccae898710be6ca4159905103c21db432396ab03425984872945f12365c42737dbed131a25fccae898710be6ca425f82b320160dac82881e10d861db43239aad2922108420e941b1cde3ad4a2f993121ca16ccafa8e2f034205cc0ba84912d565464aa3980326c23da417f91f100863e04b2f8f4720823cea826c98912fe01eccc699cf31f20c6403182ef209a0d64a3c5b3986325602deec97f03d201ec04e836b2b7646c2dcdd3fd07e66432cdcd3d333716af6a7292c1179e6872d9acf1b116d644e64d89871962462cc894fa7892a2632d94db290d8640b2d94c98d365226241529bed1f4e1254361897d12fe07a403d99e3366a6ca44c4898d12fe52fc7d3897d33c601ec0f482a537da04a41cb84950d866af47d3897d365226244c6897f297e678c03d81e902521254df686c30eb26e6c4c69bed095612cc7d3897d33226ca44c4897f33c601ec0f482a502520e5c24a843d0d8668f4a76816f2c2a5c04dee930b0c2a3edc2b88617348e673c3d194293672232c9fd9596b737262c2df955d2eda480ca769b9b1c16661cd8c8e831f6e691ad5edabd29a2388c4c590e50b7e249488e93852e02480cdcd97ef2bee3d249c05b35930e59ecb62984b366a191ca5d5b9b92fe6214094976d03d210f4cbc95a5265647c4d23804301d26e6c0ac5b299f4e6fb44c69b29363645d4df6898d307a3ff2d8dc6c3097a67b43b4876f0ada5d749255b299f4e26344be9bed12fe07a403d9b2930966c6c4be897f37da6ca4c258fa737121b0cda2807b131a0e5c24a948332516c6e8b09885332e05c47f78fd72bee44ecd8d5929931a0e5cc959929353e6c7ad94c98d092a6fb421e8fa712fe6e24d94897d00f607a409483970d86261cd5e970131ae4584c42817134ea388cca991ed2e426fb409498d712fe01ec0f4916102e25a24c4296152e061f84d3a86c308f642cc7a09af90c1a16ccb7f50b392fe01ec0f4916102e26214b0a84950252480cdf686c3332e54ac11195f736320d8c93f93c51d060644d23911d2ab2185c30a85b321655c86cd595f71e5239dcb905483856e3f5c995950d290655eadc4cfa712fe01ec0f48129131a12544be9bed3712612c92b8fa700f66fb44c68397092a1b0c7bc846508ae55ecceb85bf1cf53de64c69bed0c8e55f44be984b1f4e01ec1cb84950d863de432383970d86439422c957b0d2639eca2c96fb0b66406c29992971e764a4ca0a4f79b3ae16fc7bc5257a2c26214ccb846502e23fbcafb9b19227656d44c593790b7e254c44788d724ad6e264c69bed097a12ac2598fa712fe01ec0f48129072e125421e86c312fa261c3ac955d22c2621490194ed02e255f4b0a9af9371216ccaac9279348e673c0c897ef043a472cb925b458d86262c2df864724f2254c92591ed2afa19bcda2971d33913e9eb808982a6f7261c42f8e6eb53f3fbc89d5b1bb306262a7bcd2790ce247b2d9ac98330966cd2a5dc98d26563ce4db6812321ca062c349911cb3af01ec0f4898d09326fb44be984b0d86675ca5d86470d863de4b7d92790ce247b2a5dd32b2c5e3ce2733d57d1ccd6af64bf807b03d2263424c9bed29da191c9be8fdf357a)) (q (ReplayFast.packedGroup 6 0x3612acfd59f25c1677eacf8d84b06b343c69152d59a1a4b5295fcd0d1a453f0e7e192bea9cb539495f4fa59f4a4afa960d4e525814ade6dd92b6a57336ec95c51a79b76469a8c9d29b22b6464a8edd01b23b547e623f91f8b71b6e344c55aa5a03a6a92788ce0b1e215b7eb6f9834a73b4e744c34f379e6e677ac78d8f1130d4d3e9a7898a9c871b84721576faede3ceacdacead3369393e727898c9c0f381cad355ed903e57b2869d1c321a54ff63b493fc9e033c044c5598f8c8e663ad80db01131964b6c968988b24f1b0cc9356a38dbe5a8a7e5cfcb1305593e152964eaf975f2c4c64e3d817e38f2751cea32df96d7615b9b5c9d573aa47554ea59d423a8c7525aa787066a9a74cce991d2d4a8e7df92a2a0a341444c05817b02e2632982c25926096e3edc78982a42348444c550dda1ba260aaaed55d130953ee7df94faa66708fc99956559c0e5952a79d4f337d53efe7dd8fbea21f0a7c8875835acda41fc94d8f629f932c745c58faf16165dc47e456ad91364c6c7998883130e5ab4c1a8f7137821ebabaac93729d14e7648d939cb593246c3619ac8b3170afc24b838533165d541d49326a5db191c9765bd78d8a245c75f58db85f642f2a4ad45f280d60a649b88ff30521e8a976d2ed0a6e4512a49c97f00f6684ca4952ed93166f84def9515326246741f392eca64f0ec4a4c9327262d5036224940cb7b7260c4b09bdaad6713dcb1f589b8a9258faac5c85f2b165f2a8a8d1513135617eb1b96689c43456c7105bdd896a12b44bf809d092e0dac9c49bdd30be118c9fc932a9ceb41c4969570dae1a6b6ab68c39d2da14f661fb88f507f24f6294ad0af0c764a529d0c98719364e82b86d70d1cea12f44c64e759cea0e5c4c64e759cea5acc4c694951cea636c4bf91c137ae10f480b822737da24fc4419034b27b5bfc9e9993c9ceb263473a94952e1a53b4d5d4e759cea487c48a85bf0d86254c4479ba6a43f5c34a4a921f29da6aea90fce7512a616fcb86898704962454a4a843d22f20d2c361942d243e3c04ad0521f930e108c1da921e9e031c6447a91e89ceb2634deb970d13120aac9be89892e1a261ca4a8e751e0216fcb12898905560d2c836973f24b53c06b869495131239d415585bf0d86261c1a598db12fe6fb421e849734c6405c8bc89152e7e44749e999b7270a089c92d94cf1e0247d48f48f3f1e3a23f489795c1266e4cac832512f91061eaac6dc98d31b62494897871b0b7e254c9a8935b071a43429a8d8db225e6fb49a89315365d4d469a885bf0d86636c492912f0e36254ca4a970d37da10f4d0c937727a617e47b8925305561f7415f82bd2eaa4aa4c829499299e54341d69726b65f16fc3619b2f2eba2494cdc5253924a1b0c2df93d3087a405c113895334321c6cdf69a63270a39ac7dc95a1299e494a9bbc5bf12a610f4d0c84970252249438d877726ee097412d900122d23ff41558ff525525434a67945725414d46c6d912f2d1216fc4a99bed10ee4d44df69bd70e7624dc81a5351b1d66fb4897968910ee636c49285bf0d86525421e90170bf26f5c11387810ef21eaac6dd8db131956869e993851cd63cfac6dc98732ba5c32897d4952e1a6bbc4c45157a00e18643d65495ae1a525425e898ca92b6fb44c1898d292a25fc4419bd722ad5256a4a912f31b65684492895337da1f5c9a89bd326f55686cae970cb1b75c34cae8986a25f5c34897875931b544bea4a89830d865c34c6d89250e36254c323995d200244bac6dd95d130d52564c1970d37da2624a4a98db12fe6f5cad058db84aa636c4c65495a92a25fc2b69bed13066f5cd415495a92a2634b86898905560d249b05495a92a5c3412d825d274a261c4c4898337da263415588770c8e1b0cc2091eca92b1b6c4c158418d8624942df93d30c8e4564d26999b30824e14a4a88fb36194e96b86995d13194dce4c1896126e64e92de9c95313061b0c3239494b36b3ad4cda53fd90ee1cd43d75b9bb7360fb49fe558d8ada5564b6f5605891e07b4da0561fac3e5814ac69108ae1b5c3436185bf365e1d8cb7f86110c1a69843289bd2a523571c9e08f3aad8f260c4ad96c6b60b1254d829714aa5f01240a282592f695c36b869ada9fd7260c0948feaab4321ec8ab570d931a5c34ad089832a5e4a4491584bf2e0148ae02489830c8e1b0c21e8915336e48ac09286db23da0784cd0522b872e261c48a99b72d122624ae189830c8e612c79c8fcf00be5c048ac922b34a63da436d8607230d4a4694884bf2b425c044c15291b7da21dcad089830b7e1b0c1cb8987122a4a443b69bd10c8e16fc36187d72da6584cdf4857334c2692493c529193124a4410082ad35e2089cde25291930e1b0cad089830c8e0e5cb86984b13121b6c8f69159358154bead0898302865c02d14d5bb1ec156863619983072e261cb86984b087a04a4ad096892da22624cf199791e7268a4a97863125215686cc1843d072e405cdf68877044e16fc3618915378b6f14a54570d931a25fcdf6887b2e1a25fc1cb876d33da2624d669180ae1b260c2869156b6b315ccae39b58a3eb47d48fb573dac523d5cc07576d9ede25fcc258f4513061254bb68fd7348e01ec995927924060924101973d2fdd455e4bf856d22ad677ecef8982a077260c5f291972075588649f941ea5cb35ac4c58dbb19ee) (q (ReplayFast.packedGroup 6 0x6fb43eb88770eda216442d897f2f2a24dcd42896135d65a8cd638f611fee60dc8b580f124aa4144856991a9ec725fc0f49a13348e3cf47129463044e0bec4a18f6331715a4e4bf96931c2e261ca969bdd364154b6b86898b326a6ee4a965693ae1a262c4bf993513065a4c4c3952d36e76dcc8c25693ad266fb4c9a89832c6e1f5c43b86c312366b24c1c90290ae624ec85b97590e2a1c3cde794a70b6664c2b49d9352e1a262cdf687d712fe1db443b9a8537421b0c23f969337da64d43eb88772a765c344c5847f12fe1db4d4290bf1c2e261c1078e6d007a03ac01990730666433ca5050bfb26a5c344c58983217e261ca62952cad276584df4983f130e21843ff8801041e5a4c43b864735d6499ab49c9831cda00f4075807b2101385e24b81292e1a262cc6a876d12fe246ca6683db1e0e01ec70b50bf8c8e5c344c598d50eda1b0c4bf891b299a3e9cde590bf2d256b96224897f37ca0dccc268f06b1b325fcb0e960105ee42fca3198d8b26b5c34c9a9ae5210e26343619061097e40b2830c98d1312262c1529764a10f67144c15ae5b5ca66444c68989054a260c323897f0d86421c8ad81e123d9421e4c19935131a421c25f9700a5c335ac96a92f5253a5be4b7e59dfb3be51a48a491a725c240fa843dbed12fe6b9402499352e1a262c4c4908712fe0dcc181981ab5cb26244c682a5131a2624df6887735ca1cecb86898b326a0e3423f9061130e0d54211820f338648ccc9690e32a821ddc019914321f2455a830d935131a4184b86898b131211fc1c697d1097e6b94bc794ed1ccd41864c68989054a260c4c6993520c212fcb805061b7da21dcd72898d2e1a262cc9a898908fe41843b69779130e0d5410797411c995de6b86898b131a64d44c4908737da11fcbbc820505d648dabbcd70d326a6b944c58989210e25fcbbc9a4d00864dcabbcdae51306191c73353738eda260c3239bed10ee1cec17e83033036456c9b989370f5939364c5898908fe5e0c72697789ccf1b0c733577993160e344c4847f06aa108c107923332123fbcaa093cb053e5de2826d1a7207d3ede8d38f72b5cb26344c482a5131a5c344c59ae512fe64d44c4838d347a53b423f86c32fa23edc21e9017092e04a49d381e922f20f9c73b8fe509664132d72c98d35ca0a944c451ef97ca2fbc4c1919712fe52f458e9709179e6e72c30d2d51a124a74c1a9860b5cb5c344c589830c8e1b0cd72897f23de26244c6847f37da1db443b8fe31e96018cbcf898712366704988907b35661f94acb963126f248fc89490050b8e205c77d5631ae1a262c4c689891c32384c23f8fc69fc76fb443b876d12fe64d48f786c313125c344c58fe306aa4c4483d898735661f9448d95970b6658c49bc820d23e648fc7b887b92a7a3f9479e803d2186482ab18d70d13166fb44c489830c8e1b0cd72898d08fe58c491b4efb902a49a2ce0c98701d2018c7a5922133823dc477d579f93120d5492d50c382ca5bfaa9ec43d131a5c344c5838d28c53f8eb86898b0d862634c9a843d1306191c7f15935ae1a262c4c491ef326a67144c1898d0ada5a04df6887b347a57f43ba87732eba54f2c9ad1ef2e1a262c4c4898d37da64d4d35898706aa430cbcf992ca18764d48f7898d37da5e7c8618983131a2624c9a9a6b130e0d54b86898b37da48cccc8898b130e083c1aa847f0e7624dc3b688770f5a65bcc708e5f2a8243e4cf850c3ae1a64d48f7898d37da5e7c753864713162624d358987041e0d5423f925b2466642480d90c32b8a3a04a4690d2a187191c361873b126e1db443b96a321866adc3d6970b2df64af4931579f8eda21dccf495fca1a7434caa095bd80660a4c90d50d3930e083c9ad83952c7a434cade55c5b1a65714b344e6d93160e14783901922f25b3ca665935931226341529935130e2634b86898b131239b4d1e9bed06aa48ccc9686c337aa58c2736d70d131664d44c3898d13120d54c9692330d866fb44c1864735ca58c61c2897f092a0b9c17682e3217a58c40758f06a02b3424df09870b26b2634b86898b13121b0c48d9935202a68f40b594ed0c2e47b280ad70d131625fc48d8763202a0124a66898d0d86260c3239bcaab2b2e2c7d75861a5be5964c305bcb892a6f2a80ac763123653344c6970d13160e144bf8989202a6fb44bf970d131621dc48d8763120253344c68385131211fc36194632b2a1254a62996729da6f2cabe8fe3008600f4a9d8fc71e7a2054ae388171cda49cc77a932b2f3e662280ad0150252125cd1e99e302de07a48bc8e7707ce3f9499491f0a02b5c344c59bed1312263443b891b0ec62404a6686c31306191c24a94c51fc66f2cabe953b0a1e2054ae38813102e1eac77a912933113f8e1c2897f28c61254a24803d379547be4c6970d13162624155847f23de12f471151ef931a5c344c5838523de0cf48158fe32d9e52828f7c98d2e1a262c4c482ab08fe5f2ab7ecd6f2df9670603180e9338247bade0d2b71b266f047b950b7a16e16e480a96fea79b4adcb2c93cd1ee54c9eacf9860b78345248d353cda79a469abb1cf7327d65d8c8d34e97ae22501c47c9ab6adfb35ac4c599df28d245248d38f7325c34234da9d0452b3d3bbe6b799dea52b32c496699652a6542be85792951ddd39ae7358a0936a54bf697e8d909f5b3eb497055a79f5a) (ReplayFast.packedGroup 6 0x4ae481f91a71f3a363c6bf8d6f2c4634a41a4836b262e0d0ab86d84b2cf645629edd68327fe4e149ed57b1b0965ec2b46d6692d1d6166c2c9adb13155a2e4bf91092d166272707c141027a25fc0f0809b092a6794707839d04465a349fc847d2d123d84add8375096e4fdab44c14d02a20f4a9fac37527e961664c49935298a261288cd11930b25a2e1b1984c9cdf26244bf81e101363d8473780432d1561bec3799deb7c73ebc5ec898317ca64948cb92ad37c55bf66b596fcb26b2634c9a9689353a5a24b86898b2e160e34df6856d2d023f7adf6d9c51305677e6b599df13155a26b85897f326a5a24df69a57130e612c3eb998b2da657bc43b876d350a60bc0f4970d131626341c686c334d665fc32785b32eda59d2cbfdbed12fe07a44c698531e8e4cac03d997ead135c2cc179bed326a662cb4494a30a1e564ac17d70b326a662c4c1982f34d76fb44b087d72d1269ac75398e92946614c43b873b307e3b0cab9889b28ce69a43fc87fb324e3cfac17c97f33166fb44c1970b131a64d4753982f32ba261acc5d70b087a64d4b86898b37da1f5cc6a897f10ee1db4d42898d331604a48bc8497202e39dc1f38fe531f1662eb8599352d126fb4cc59371196221dcb86898b0fae6354b818c9d16161db44c6897f297a2c745c58fbf23de329465c898731e66dbcaca9b1136d640ec94a99471c8a260c8cb8be51a526a14361843d208a35ec8ca8d6b179e414495692ed31225e84969929d25be1254df498d927d65964bc98d93257240fc8d38f9d28ca35bcb118d0919ea0a9467558f985f663e2df4d0451af65d7c81084bf08fe3044675977f19ea60c4c7f92f72cb2588cbc98d6f1b26519495c8f9d20994dc6b85993537da21dcb86898b0fae662cb818987131a260c3239371307e21844319be90d8657fc7a382492d6a614c7b885b30c0250b479793ed24f157fe323970b12fe261cc2586c322b257facc5d70d13166354b85998b12fe6fb4b8599352d1221dc3eb876d350a1b0c21e970d13166354de59ac9130626340948497202e45e48be8e77044e210c9ce970d13160f9c7f28feb2e1612f44c1849702521b0cc9a9b3b30966f341a5997932e23d1cacb85b32cba49e480d922100663c1cbf78e3aa73b261c9ce891b378a1b0c38798171cd6491ade2d5970b666f12cc5d4ed0c8e26344c184bd092e698ccc59270b59364d43b686c335925c2ccae898cb593261c9ce9bed326a6b2448d86c32e1621dc9b890b7131a12f43eb970d13161254d8097590e2a1c3cde785b332614dc636f9370a2fb45f4a7b9b3b130d5c2ec9a970b353a5e74b86898b326a6fb4b8598e7130e0904dd1834b2bd55dbe854976eabd7639c3b6873b126e57acb569ab0b7475c344c5993537da5c2cc73979d374667147b1856d31aa04a4bea8e212e163d8cb86898b326a5e74df698e737466354bea812934295f564c6849728195e76c9a9bed2e164c6c3b6979d2bd65f52bced70b338a3d8c2b681292f3a3884d0a579d9ec604a4c9a970d13166fb4c6a970b31ce261c1a5979d29da263424b9277227e684c83783011c4a42f479e83a9075e38b2bced8d50d8615b44c696812f3a6aea710d4ed131a125c7109493240168562b69349131a127cb408e20a27f67142b6913f342a524e0ec91ce9ec75c2cce28982ae175c2cdf699351ec65564b694f639ec661344bf837329255e5694e9659264d5c2e4bf8f63292602741b6984cb7971b0cde553279ad6262c6bd9045264d524e3b69bed10ee3d8c4bf99353742524ca51873b126e5c2ccf4850f356e5e54b6996a32146260aa49c76d37421b0c4bf9bed326a1f5c43b9a851ec603a4b86898b131a524cd75806f03d204a424b90812362010c886997f2406665ca7681991e8e49e42d99852b5d764d4df6897f1ec603a43b687d710ee2634a49983f10c26fa4dd086c31306191cd759bcb331e49e4b7d85b32eae614c7a3947d23e1663ec9a9bed12fe3d8c3b687d710ee6a14a49983f10c26e84df4898335d6191cb86898b31aa1b0c8f6998f0dbe55b4da8916b12b649541f4984d1f4e636a886c98d092e04a40f4806f37da1f5cc1f886134ae261c3b69be931aa1b0c43b864735d644340b5818b24f238fcb7d91652eae06947ec510d8c8e125c3eb91ed331e1b7c33c956d05f66d448b5910d24a9524eb86898b31aa3d8c70c94931ec6260c32398aa9ec73d8c4c6582fb05e6f3ade5d15b03c247b27b1cf6333226f2ad35c7750ee658dcb1f585f931611fcaba5bcbb79625fc7b180490d8664d4df689830c8e58dc4b08ea73572617cb858e81121e69acb08929b10de21e4a1593ed1ed266249308f372ada3fe48b59255118222ec47f5611b57225844bf80490fae3df442b85732bde565cbb787390fe620741b98f69285569aede59bed326a3a9cc2f86c31ec669ac4c398432c2224e4af788feb7973d8cb86898b31aa47047b184492e1a262c4bf80490d86260c3239bca9c5325fc04e8e289ec76fb4c9a88770eda6e847b1970b29461cec49b99e90a1e6adc7c796a32b26260a7b1c97f37da64d43b687d710ee6a14b86898b31aa3d8cc9a9bed2d261f5cc1f88612da61db4df4970d131663544bf8877350a6e8436189830c8e6bac7d397010d5a0784c9d9a471ede3c1c81790bd1286089c18082fb0f46143ca1556a3b26a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c45ec9925328e5a2c8cb8be5297a4f8c7a08b0b37c64ab4bbf8ca732d624dc814596b993a5dbc680930f26424b6cb2c96fd32d639fa9f1d93512fe61644c2809b03c242349f7900f2d0656e4a7693f51ad6262c6cd817302ea3c54694903d1306611c58e8b8b1f5e6cf46099b6f36222f3ca1c989f252a32c45ec9925328e5a2c5f29a47297a45647a393e31a024b84846893720514b8664e8ca5264232e494e92e123425f2abb7cf650eda24dc39d896110ee63a4d349ab727e63cfc2a48f1d2edd4fd63b68937367d4fbec9a898527de42340a18937027a05047eb876d367e262c24a975ea79b651c652932119724a74c4892df261e4f3288cd11912fd4cc6a51830305fa143cc0d53efa11a64d44c28143126e4fbc8148986b4d31cec43b9a68a7df64d44c2814122b23d1c0b58b1d12fe2e2c7d79b3d18266dbcd88809b03c22f3ca1c989f252a32c4aec99472d1605d4a76908d028624dc09e876d367e35ac4c58d9b348e6164a5e820327de340478a8d2926623abc97992d116164a74df192c727d65964b7e996b2c454cc6c9a898512fe04f40ba8f151a52304c0f08b8b30b22f3c84681410286366c49b8fd70eda6cfca768b1d1f5e57640b59b3d36de6c44a1c989f252a32c4ca3968b22b23d1c4c5820327de34044c191972c7a2f946b594bd16166f8c95692c72efe4b54653929d261e5964b7e933127ea64d44c28143211a24dc81453f5993a39fc6848cf727ea60c412f8cc4b2d7342467a94c519d539feb1196f9210a39fccb553f5931632c49fa5331931605d4b1e915904064cc29faccf519ee33acc18847f1cbe5452970ccb1197234045c5908525e633acdf0991131224c3c67a96591a124b8473f8b0b255946864c590e508fe46846759145322262449f58cf52e1b5964684970c9e2b542478a53ef92fe260c4c5809b0eda1cec4b087d710ee528cc749a690a1e3d8407495b127c63d34ded8fe505f60b8c1f29218a7c71cec43b89610fae69a449b876d356e4fcc2a497052c7d611e3469846a11b64d44c2897f03c2026c846900302864f8c1cb900f02ea071c9f7845f27ea0adcd0891f0a7df64d44c2897f03c2026c8468143207a260c807968327c605d4a76843d2006616471190e523424ffc9f7898b0b7e261404d81e1028640f44c1900f2d06400c21e839727c605d4a7691a127fe4fbc4c58495122a6d6cc25963527f23c049f253efaf626d6a9f2c9152b414236c9a898512fe078404d908d13160e1424a93f527ca0adc15c9529201e56e40e3817327de45629f2cb1d326a25fc5c58faf367a304cdb79b11130a026c0f08bcf2872627c94a908d131653446759071092a4fd482283851ad6366c6bd8bd919626164a5e95532f965d7c4c18be5324a439423d94ed02ea465cca39beb28be5a249c7900f27fe2c2c956977f194e4f9467a9a29131653446759beb20e241146b58d7b232a4b4cc7f9b5b25b64b7c95b8f73234e45246c997932cb26dcc6945a299a024c3c96a8d0925b64b7c95b8f73234e45246c99793329255e4c53843728c55a264bf81e1013654a411193f92d1268a2963d2c72c565e82b45d96d1c8a58ae8c5962aa11b2c74c9a897f1716261404d81e1179e52f4846903d17ca6164adc94ed201e5a0c58592ad18263ebc5ec99251306465cbbf8ca727ca6004afc895322361a4cdb79b112872627c2df8cb1328e6cf494a9b4927fe4514cb6968b092a64d44c2897f03c2026cd23891530b2254c2df82a5298a200c93991e92bc25c3c9ad90e727f23faab45cceb19ea071c9c79a47092a4fd4b4597a1122a366cb9a895322365a0cafc89150b7e59f4ad08fb90e321cbc84d885b10c269244838eb921cd5cd6680930f25aa3424dad8d7b27a650b486399491ece4b7c95b8f73234e45246c99793316235a4b118d292e6a46129f7d1f1008656ec85e82f305de4fbaa55d275076642f27f5cf412fed4236c9a897f30b2261404d81e1027a42340ba8feb23c25b2c80d8e06a11b64d44c28141027a25fc48a985912a616fc6cd8d7b163a2e2c7d79b3d18266dbcd88809b03c22f3ca1c989f252a32c4a5e9529264a3f5c7088f6d092a383c11193f92aa653b4aec8ceb2d120ecc4c18be528be41c4df58f611ad2465c0748b0b1f6a560495691e92efe4de438d8ca727ca261c64e8cf5312e5d2c694983125ee60d4b2c97931b2645248d38f73211a4b8c96d92d3232a4c82737c44123656c8e4bf809b06ca03bc8345859b26a2614c2c897f013612fc9f1817503c2050c807900313126c8c4c5847f054a39bc05f80c12956081490e570dac465bf2d91d859326a26144bf809b131212fc9f19b232e1a261ad91c989326a25fcc2c8985013612fc9f1814303c240f4d91900f29da16fc4c18925054a5a0c25f8e23279e47e290ec989054a26144bf809b097e4f8c0ba81e10286403c801963523e2010c90e80c5082248d496c926cb64761641cb843d326a26144bf81e10136050c80781c7097e6c8cb02973336096c8ec9a897f30b210f46bd8ced163a2e2c7d79b6f362226140a184bf3646026c9f19af7367a5764b43907103c240f44c191971312400c0ba8be5201e071c9c78bcf297a304cdf59085348e0a94a62849523664b4c6b4968b2e1a261c64d8ca516166b3c9568cf52efe63fcbd692db25ee4b7cca497931b26) (ReplayFast.packedGroup 6 0x6b9c85e4e0fb26a261484684bf09821db425784b713a6616470796891d4e3a04d6185f71e2a1f847b293ef108a44dcd4d4f15b26a261484684c11a522e2cc2c89d3179e3c54707898b097e12dc257876d2d1224dccb79029193a6b0c585813d02823f5c7408a1b0d922464dd091971b36527443e91892b0552763b68f7d126e23fca629967119643943d69ab7305214cc3259265293a4efad61d93512fe2e2c5e78985211a12fc4e984b7095e13043b68e0f2d1224dc8148c9d32de3a9c78a813d02823f5c8cb81e10136691c6948d9b30b26b0c3f08f6527de21149e492f31616560ad61ccb1326a304c58e897f17163ebcdb79b11179e50e4c4f8985211a12fc4e984b7095e13043b68e0f2d1224dc8148c9d2ece23fc44d8e81123265bcc708d6b13163c546809b25252a04f40a08fd73742465c0f0809b348e34a46cd9859297a631458594fb2e9a5a2c9908ca5253a32e4d619be12cb2677c6b78f51253621f441f984d27da1254a6292152af633acc118cf527923424c3b4f51b26a26143b6919d1ef96b0ec9a8985211a12fc4e984b7095e13043b68e0f2d12616458598c51d022464dd08f9510ae21f49f69935130a25fc04d929b309a4234260887d196212fc4e984b7095e1db47079689126e40a464e919718262c74a5e8b8b179e53ecba68ca5197235ac6948f151f5e6dbcd889439313e6c9494a97672d164c8494e88ff11363a0448c98e11316340409e81411fae6e840f09a471b36616424a94c511963c1c675921530463af4d61957b19ea4c3c684965933be35bcb1197ed25e63d443e484373329560e24a986f9ad6340458e9b6f1f5e6c44c9a8c13364a50e4c4f9295130a262ca628ceb20e24b4494e8cb12ece25fc0f0809b348e52f4a7d974d194a32e4df0957b2cb261ba9f7c76d126e23fc7be88cb30516f866588cb91a023ebcdb79b112872627c9879be331225e34df08ceb25e64fba8cec93711fe5314cb388cb21ca1eb4d5b98290a66192ca4e919caaf74a6cc9a898512fe026ca5e8b1d18266f8cc48807b2af6560caf1960d33dd485693c96fb131604f40a08fd732ce3c1c872921524ce080c80d8e072a515a264c5813d02823f5c4bf81e10136691c24a83852d126e4c9f480771e7a3c1ca3190bd086e0544a6698033036523423b82df1cba483a707cf151a022c74db7993512fe2e2c7d79b1118262f3cd929439313e4a544c2813d02823f5c84684bf09821db4dd0919703c2026cd238d291b3612bc25b89d319626164a5e99f3313245c46bd8b0b128624ec9ad849529f6383cb44974d19d64fa470399472d166facc4e901b25aa600436486cb23124facb2c8f6725be4adc81f91a72292364cbc98d6928c6386a78ad935130a04f40a08fd7211a12fc260876d13a661644bf81e110ee3e3c78a9859326a261484684c1097e1db43eb887710ae2184c628f8f12fe6e8409e84af096e274c04d99f3313245c4707893b34924d6c44b8495207a5a243648e07133245ac80d895b1f62227cdcb4f1593163c5449b873b294660a4753933132de408475e85330c965dbc87295ca9e2b04f40a08fd712fe078404d9a47095e12dc4e98495070a5a24dc993e900ee3cf47839463217a054417d981aa07b16fc4a98915322e60aa9f7dbeb27d542366589859163a6dbcc9a897f17163ebcd88898503c2026ca5e8c13367a2f3ca1c8bd9313e4a548469a4727de4e3c807903d2b725a0c0e3898317ca6494a769197328e5a2cc238f15130e326c9d099ab10be32949638763272e35ac74b8d0126424c3c96d998d13de0acc1528e6f1a5233ac88c965919ea567c5858d09255a5dfccce92f52df235bcdad95a728d23ab495c92f3207e4becc2791a69d2f1cec4b087d710ee69a474b5397930e6d24492939728e56636c9a897f30b23c544c392c7130a07849f795b9013640f442f900f2d06260ca76984712366632963d93518262c744bf8b8b1f5e261404d81e1179e2f649f7903d324a6dbcd889439313e32c4ca38f1527424b1cc2c898710be42348079683130656e4a769847367a4a54b458173348e366c753876312365c447569b4925e635ac96992e105660a947eb8d2919d63d0494e8cf52ede63fc680970ca5c3261ccd5898310be1d8c48d971128be4394be54f15b26a25fcc2c8985013607849f7900f2d0640f44c195b929da611c58e8b8b1f5e6cf46099b6f36222f3ca1c989f252a32c45ec9925328e5a2c8cb817502e62f94d23908d297a3c5469492e121820adc1528fd708ce33ac7a0984b008600c4df58d9b27ea56cc5858ea71ad66f8c956976f19ea5dfc6808ca725aa3424987929d2cb25bf4b118e7f2fda09841328e5ea5c34b849f19935130a25fc0f093ef2b7205d4c2590d9211a05cc7f789372c6a026c80781c730b266acbd8820308661104b2f900b3006551ca0582270a1e0d8cce7835335860b94cb552e1a7c625fcc9a898503c24fbcadc8173309658d40ba908d126e026c81e8983201e071cb41938f30b21db4970897f309643647f784232f62080c80584330882597c8bb9a433006089c14d90f0a5c3262c4a9888f3692696acb5c7b924614f8ec9a897f30b2261404d81e1211a4fbc80796832b7253b49fa8d6b131640f44c18ea71b3605cc0ba8f151a52611c58e8b8b1f5e6cf46099b6f36222f3ca1c989f252a)) (q (ReplayFast.packedGroup 6 0x11f4a68898b360e593c1a480a70b7e35a4842817529da35ec0a1819f2a52366c5c582231f7a3eecd8995d932264e849698cf531fe4b6c7da8495326a26140ba952927f2088c7a399ff13a6029c4c387632a72262c48a819f10fe6c1c4c48349054a05ac4c194ed0a965bd444b90e729626f248b691db1ee2512cb25937526f2490c9178333201a4fdc7a683ed27aa140c9b25375931640049ba93d4adeb262cc9a8985122a53227dacd0125023424ca4979325c64adc7b991a72292364c7da989d0d1e5bd4a255543931264d44c289d329a2262c48a954326b60e5c9355543b26a2614c21876d02e6274c0ba80a713120a94b5e8369069254249b599ff10fe53444c589150b7e05ac4c194ed092a550c936964f2fee6c1ca94847d00624e3cad989970a1e10dc9cc8e8d33523a3cc7b91e8a7330f6ca4b98fb023e403cb4193ff223644e4894938723f563de9bc8276aa5f366c8a459919a2e431c3f595cab0674d6c1c29833131568d63b69a349f672c6c7d954f5acd253d2baacea72cd253d2bd7d4ed22fd6c8e8d39b919b263e72aded5bd130d5086a109b909d03050c74057479efa159c91453138ad64c4a8a9c98b112a454a7dbcf9d1f6d680ebe49a032e8d5c563ad968f2727439ca9cc56b2a7150de4c3875b286d3ede95c8fb6afcf24ecbf3516da2da4e4acccc8830ad61424ccc508db0463cec77a9062b703159cdc05a23a6b60e14d1154f5a96253d2b5ec34b2d7961667b7894307b55af6a848342ae7310f47f79738b3ff64d44c299ff2d7a261c48d876330b212fc7405859b26a25fccff98592d7a261ccd5908d130a026c0f08f9100ee5c540769b232f5e6b94baa900f0182664422191c3071a106ca978eeb1fae402acc8d93512fe6164cff908d3322260cb5e89850136261c42f876303c25d5480796832b7253b4c2398f7130e246c2df8953111e4e64da4981cb1ef326c6098b1d17163ebc5e78bd9324a32948cb8be5297a5c5458592ad2efe63dcdb79b1136d6627cbb096c91a526de4a998e453606691ccd580f11b364c84da59b5aa6433404990930f2cb23d9cb7e8449070a3c1c1128495298a0f7c675811f19ea5fb4c365755b26a25fc84699912d7a261404d81e135ca67fcc2c898733561d8c7c880771ed2050c0a0963d130e246cbaa8fd7130e66ac4c188c91fb253b47d4958aad7b25fc8469935130a026c0f08f9100ee66444c199ff30b25954b5e84bf1fea403cb418e33326a25fc846898503c2026ccff8f9100ee5954b5e84bf1fea403cb8a80c1018a12bc25b80ed36066c8cd3c96a71f9a3f941058219249a12fccba524da43610a4b33924d36bd38ce4c58953111e6d24d2d4ff5827a69e44c58939111e5edab5ed935130a4234b2a897f013607847c8807733fe6164d729a79229e262c2df8953122a223c49c96bd26f244d44835ae5930a04f40b995b89d7f21843658ebeb2eb246c3b19974b3ff67fc4c3908d08926164c9a897f130a078404d891b348e6c0cd72898b0b7e254c38d98eb23d25c3c8bd52e5b0624b92b64c17312fe01240f0809b06da5b247fa8e3320d20314a5659ffa11a64d44c29655089225fc0f0809b06e66c0c7c882252aee01dc7eb914f264a4074cff9102a11b64d44c2908d097e5a248158986ad1364d44c2908d12fe274c9c49935130a423425f84c130b25a2470787e127de2c2cd334e0f963a6dbcc9a897f17163ebcd888c13130a078404d8e0f201e2f3cd929439313e4a546589197297a616484684c1097e1db4b44893711fe2c2ca7d974d328e5a2cc6296831f1e34049ad99f31ad6262cd238d29298a33acdf592d5253a60a494d887d309a3c1cd3385330c9656b422b92112df6577c93c895137424fb2ad6d93512fe61644c281e10136383c8079683211a130425f876d2d1224dc5859a47232e304c58e94bd17162f3ca7d974d1f5e6dbcd889439313e67cc4c594c519d66fac6b58d291f1e3404d9292951962651cb4592d5253a60a4ad68c9d1236409ad33d935130a25fc04d929b309a423425f96890eda24dc47f889b26b667cc4c581e1348e58fcd338f411236523464e95ad08ae3f5cb5399caab5b64d44c2908d097e13043b6897f2d1267cc4c581e10136691c94d984d1e0e1254c2c8e0f201e5a0c7c7893711fe4d6c5e7938f232e34a46cd84af096e274c5c595ad30de3454bf698a72d4e047c21b961505ca0f7ac14c4bf09821db4cf9898b298a33ac49b88ff11963e3c680935b1ad634a46cd84af096e274c658897f0136638c7be98290f466adc64e919d0c96143c9798ca508ae611c7b093eb197256ecb2c921133be5bec6b792792c461a3c684914530e13e3e753876d10ee3e3c39d94a330523af432598472edd5a26c9a89852d12262ca628ceb070a12544bf809b1c1e2f3c9c79197211a12fc2608d291b3612bc25b89d330b22e2ca5e8b1d18266f8c58e9b6f1f5e6c44d929439313e4a54838898b070a35ac24a8d29196225fca5e919534ae6b9c64e8b0b32ce53ec23b974d2c526fac65292d319724a74c4893e7264d6f8e6808b0b36de3ebcd889b252872627c94a9071131641146b58d7b196253ecba69beb25aa618494e8cf5264e6f8cb2c812927d64e9cc535689b26a261484684bf35b558ee48a89530b7e3df442b87fb21a258ec44b88951da16b9e17c82f505e2) (q (ReplayFast.packedGroup 6 0x225444b94b1054a1254d839425122a16fc0b5898302e653b48f49379263e4cec4c49935130a67fc0ba817336f66bf4cff9935130a05ac4c194ed1312274ca68898b360e3c842df891523d24c7c0b9817536f60d54a128eff21de2254b3887251f423a84c9a8985131205cc0ba9b7b33fe274ca68898b1e42225444b94b1284a585cae38f9b29114cee4c395390e2e439c99d8449044a45ecb9996192b8e3b4cc878f4930ce0a04c2e90db32794cee4c3982710fe1db448a85bf130a05ac4c194ed26763b4c932990f225213e4a0e8fb5233d4cee4c3876d112a225ca5897fd0ef657cab0cd9ff326a26140b5898313120a94a769ad12c313c765c58fbaa1df21fc3b6898b112a225ca5889150b7e439ca7a850935363dc48778f1d22621eaa877d671277e1c9c93290ef20364cec8c18ee523ad3bfe43f876d112a225ca58878310a14c7ecff876d131624542df8989326a26140b5898302ea05cca76968322364f4c9df8f1d0e2e261cdbd95f2ae475864b3b929b10f65c8cac04f21b26a26144c489d329a2593c152849524da3c84c9a89851312274ca68898b360e578498f9a3f122a1db40b98eff21b659ec88f4effb26a2614cff849529da05ac4c18989054a274ca68898b0b7e6c1c8fb937910fe05cc0ba9b7b06aa3bfc78585670a8a1f9c769949f24ca088c9fc868f25013c2e7859935130a67fc24a94ed02d6260c4c482a513a653444c585bf360e47dc9bc887f02e605d4dbd83551dfe49b423e964f293264d44c2817302ea6deccff887f360e16fca76877d2a723cec9048f6f2246250c21e9112a24705ac4c194ed092a50bc1e99159044e00c43d585031fa15266a4c911e9e43262c2df89872a6e609ccff887f0eda64d44c29b072bc24de448a91f7347e05ac4c1817329da125479095392246556404d90db27f223b4479982d26a616fcc9a898502d6260ca7685cf24114d4e79d85451da64994d2893530a0668ca891d9ff0eda261ca9c982710fe262423e9935130a6c1c48a82a502d6260ca7691231ede047cb2494b11e765864a649a86a24764d44c29b070b7e2624152816b130653b424a9123028656649c7900f07de078c9de94cb1ef66c2c917958120364f5a847c983211e3be4d0056198a8a2624a5291db2c3248ba891c76d326a2614d83891502d6260c0ba89d329da12544828943127650bc81791232a5262ec1f78f532779448e48a85bf120a448c4a19a49205e44744799008b467475c3778f82a5034a04ac0549fb26a26140b5898302ea274ca7699ff22b254a401894332cde527c7e8531f931264d44c289d329a25094152849524da593c98f898b360e57849bc85bf122a47dcd1f847d293264d44c2898913a653444c5891524d53bfe4c4968329ae3bfc80d8f490a0648bc80683f9023e42f4d19902ea93364d44c294ed33f60d540ba817313a6050cb3d8fef293262ec86d9159083e00c49de91431d12488a7e8d3bf1fa249929e4cf4127925fdca6793f8b3f75a0ccfd531fb26a2614cff876d131616fcd83931f24f950964c49935130a274ca68898b122a50949ad839724d55096cff9935130a274c0b981751312509443f80a72a86261c3b194d1131624542df82a5092a49b4d839b1310922104a5c99a92726261cc1389150b7e64d44c2816b130653b4cff81432e2a240c769893b1fa649943648691248669429c9da87272566a64c49935130a274ca68898b0b7e2454aa189870ec60a9424a926d22aa53249bc968f33526904ada524389f24252c9ed935130a05d48ac95291e82439cd43c5bf326a26140b5898313a653b4cff85451da6535c932966f2866527cd285425a84a5542d89d935130a26244e994d113166c1c053954306926c4cd4399ff1316225444b94b1326a26144c3876302d6260ca76953921ce15148ed967728a96a1ed439935130a029cd89938f13120a944e9849524da11f4a68898b360e593caa18987122a16fc8aa91f726f264f411193f924860fbc19993f7319164f6d8999a8a8ab67fc43f898b130e609cc9a898513a61d8c48a85bf02d6260ca769455130e262cb4193ff22364f4c802993d275644c442e95d4a8ab59bca199455293e17f477b93d4abab69243d659a9b26a26148ac898913a653444c585bf122a6c1c8fb9543130e0a9424a926d014e4e3c23e8763069205d40b994ed1e42403c0f1911f34820d0c9b5949b335242f4aea949728d6087408f95b333ee3cf2847c68f211d6a1ed899935130a26244e994d113166c1caa19a8733fe261c9e08897296264d44c2816b1306152c053876313120d24a76953921ce6f248ed9a3ab50f26241528495326a26144e99a872fee088ca68898b360e550c2df9485248669048b85a87b26a26140539b13271e262415289d3092a49b423e94d113166c1caa18349122a16fcd438f41130e262c9e09935130a05ac4c199ff0a9653b444b90e729626f248ed9a3ab50f47dc8b89a4106864dac1b482fb335242f2d1dd935130a05ac4c199ff0a9621fc4c3982713a61d8c48a85bf29da68ecd4389872d064ffc88d93d327563ed49ed5a87acde50cca2a90a50bfa6a1c77bcef720ad3ed642e9a48a2e3262c4c3876322e13c86b4193d31e416c4e6769935130a05ac4c19197179e2f947d28c132a86326c7e08987231632c4966907113120a944e9849524da) (ReplayFast.packedGroup 6 0x51eaa04cf3b1e8e436c8ac98bb271e00c40f1815528114dae22d898502ea05cc4e980a7069654249c7936b29cd502681793c52bba0d4c91157abb26a261498f898b070a1254cff89d322724d74be5945b07a60adc0aa98baa8b7089ca445b8d994a32c4bb3898b208a35ac6bd8d01279a6e34b6ed4472e9553a616d82f51a2a53a29aed935130a4c7c4c58175092a053c9ae54e99a026e32dbdc91b36f664d44c29139092a53b40ba931f13160e140b5898333fe5f0ca71891b0eda54e4a74885f2dba078c0d4945b2f561254a76931f13160e14be19935130a05ac4c199ff29c61db4a9c8175123653a44e981732e7249aabd5d7ab21ca11eca2f95dd36b65024ae58f3b203658b480f57ab930a1db442f89d335d25f2aa2dd0bd07b6089c7b796a128b55b764c289d329da125480798bb2ba650bcb6e8f64a9d3050ca9494e91e8e088c4a18f3b07a65b762d996dca27364d4609898502d62f3ca1292dd36d6627c4c1919717ca3e949619295263e262c4e994d119d641c4cff887f0eda32c4be19045070a35ac0ba817329da12546bd9683038e07144de819f0336611c5c5913912366dec3b6885f130a274ca6897ab21ca6ba4be557ab8eda54e448d94ed02d6260cc2394e3070a05d40b989d3092a517c8029b5b2e72241cbd587df1eca529c2d992091e7e47ac9848f6f0e2a1fac1f499ad07a55eae802876d2a72217c48d97ab294e3cfc78c8619236d44e64c38c9d2e725d9c6cd9463086e111cc539a27056644e4a8a991131f74b4c8a4513993160f9c85e82272911689ec53898513a653446759045070a05d40b984951af649b4a0894e72c520d4cc8892d3229254249b55463870a26144e9817502e6261cb9c8d9b193a53446758cb1208a12546bd94632af25454c8892d322920acc8c2834b224254249b59a2700625444ad993c52272143cc7d5149930a274c694929d25be4adc7b991a72292364cbc9965931fe33d4c488cb91f7657646525b7b928610f4a7457ab90be5a843878f192f561e62be1d31f13160e144c4847f326a26140ba817313a65f0c22497330eda6decdf2898712366ddca6491c32cf256dca6f90db29363f1abe1d7c333fa261a7e3c3ab1f8d5f0e98f898b070a1db4be1946313120a94c9a898502ea05cc4e999ff06aa5bbc107944912365234019921b221e57ca98fd935130a05ac4c1817313a653b424a99ff263e503ca71895328be687c9ad8895112e439ca7a8f41299e3f5c8925a1fb26a26140b58983281e254c2df99ff29c624540ba9a1f070a4c948a98f412349687ea769935130a05ac4c1940f12a6517ccff94e3263e24542df9a1f089245ecb6a83e9299e454ca7a5a1fa9da64d44c2816b1306503c4a9945f33fe538c48a84950eda687cc9a89850b7e4c7ca07816b130667fca718953292e1db4a76816b1306517c48a968333f64ffccd88f1b11ea6d6c98487df28cd525e43f876d29da517c48a8495292e12541f488a72612496485e5497a2a6525c47b88ed11e6533c28194f524123dbcd5b822707a6566c7665497930a05d40b989d329da12549fc90db22b254a4c5d8f41292e3cec98e9209120e3dbca555a1f930e6d6c38d9539343e502485e8f65334544969fc97f6b347089ccd14ecd9286241ad5bc9150b7e6adc3d5893b1d9a449476390090c0552ae4a1902ea4b31f7c92c540fa81e4d6c790540f922a1db4b4c531fa63e254cc9a898502d6260ccff94e3122a16fc0ba817313a653b424a940f26b6225444b90e729ea52c47a08fd72fee088c9fc94ab1e0247a49df937924ca1fbc3fd8f410eda54e44c398972ff9503ea76898502d6260ca2f891502ea05cc4e98495281e441445b898737261c6438995a126120f9c1d983e107c65f2c15b8fd721b654a4c5d8f4100623ceca048f3f1e923cf4912835306ba4ef2b77c76d223e5324b775309870a274ca76849527f245647a093091e76241cc2c9208ab435a0cad0531f922a3c849ad839724d550965c58fbc9e431db47909935130a26244e994d113166c1ca1289150b7e05ac4c194ed33fe4c7c44f9001263e1db4cff8989326a26144e994d113163c8444a889729626c1c152849524da50942df816b130605d40b994ed36f66a6cb4194d7270a4f248738ed32c2d6a6ed4d854523b63d7c47a88e911de24ec9fc96172f82436ca948ed3286659bc7958fd2b53767fc43f876d326a26144e994d11316225444b94b1360e16fc152816b130653b424a90e729ea14249e49a9b1d6a1a3c7b892651fa23b947235001930e4004a9c90e7224e11248bd88f5299e4efca295127b3fe64d44c2816b1306262c3b689872a72439c2a29827113e2454800887f112a225ca589b070b7e05d40b994ed092a449c80d85311da6533ca5293f921b654a4a2a4f2b9e5642928edd9ff326a26140b589830a8a3a8443f9b070b7e26240b994ed092a476cae38ed31fa6499436586910d1e6944281949f0136436c84791d727f21bbc4768f82a93f0d54c9a8985360e16fc1528495293e088c94093f8a3b767fcc9a898502d6260c2a2898906aa05cca76849523b659dcb9190db27f26ce4ced5723b3fe64d44c2816b13061514d8385bf13120a94a768495293e088c9fc820107f25c8a893d2652b961a3c89491272e32692298fd9ff10fe1db44c49935130a274ca68898b1e42)))) (q (q (ReplayFast.packedGroup 6 0x6dacc4f9767092a6e4c82283851ad60acc6948983232e2f946bd8faf17b2649465293cd197253a48ca9891217a2c2c9699b9b255a4a74bbf92e4ad97500498f849533fe64d44c282a5298a262c2df8953122a454cb6584c12c36225ca58887f355d586e4c589152802254c2df99ff2c3657843f8876d24f95b2ec9a8985298a262c4a98e111c9e419486d95e124f6200cb65898325ce5cdaa65d4cb13115006a00838513160e5c48a935b24d548bec1892f6a9973deca65922ea803262424a931f28024a3c4c55401b26a261498f8989054a125493784bf35b54c7ec9a99ff263e50044c2898b272a274c4c38763070a3c8442f9b7b21ca6ba4be55b7bb26a261498f898b28024e541c28f2108926f940b5898307d253b4a2f96d736b55006a00898736f6217ca1b891b193667fc43f876d326a304c4c2816b179e509496e9b6b313e260c8cb8be51f4a4b0c94a97c3092a4c7c4c59b93070a274ca7698fb24da4394a2f9b5b289e3adc34693ff2b96623480d8b0b286664d44c2816b13064c7c4c5838513a61254c7d926d21ca53b4a009b7b28be6d6cae5901b308e4ffc23d8c13179e509496e9b6b313e53446759913130e217ccff94e31962326cbb3919717ca3e949619295231665b448d876d2f8641146b581751af6050ca948d9b2a722e2c7a393f9247a3cec1f48ef5310617bc8f987f71a2e4b4c8a483312c960ccc9fb95dca86750cc58d91512bb267744c59935130a274ca688ceb161667fc24a9b931d6e62341c2926d21ca05ac4c194ed27fe50cc58d91512bb24e8467a847b2822304c5e7942525ba6dacc4f99131962326cbb3919717ca3e949619295130e462ccb680a7271e59bc80781e31eda34249cd8d009edb60d47b697e325e64f14892944b0662526a7b6cf6d1b3669047759728b3bb34a4cee8d9b11f6638c7be87df0fde47cc7b8955933fe21fc7be9935130a274ca198385092a49b423d816b1306538ca76938f2cde403cccc97691dea4234aaf8f692ace089c9b792271d2a42f2ceeccb12ece462ccb6898b208a35ac6bd99dc9dd71074775835f2d713db66b592d332924b6c99358fba802261cdbd885f0eda6ba4cff59ddb3ba4f32dbdd31f13160e147905401b26a304c4c2816b179e509496e9b6b313e32c4a008c9d2ece260c8cb8be51f4a4b0c94a931f1316274ca688ceb20e267fcdbd887f0eda0e146b5817502e653b4c7d9401193a64d4609898502d62f3ca1292dd36d6627c4c1919717ca3e949619295263e262c4e994d119d641c4cff9b7b2f8605d40b994ed02860504a948d9b17163f5c7b691851e8e4394694945f2e2e1f5cdc68fbb2bb15c5ea76898502d6260ca2f8d29193a262c4e994d119d6538c65890451ad635ecb8b887f26255c5e79d8ef50b665174b8b88611f765764df59b8d0a964654bf396c6b1f75ce46cd98fb21ca116c23b847b28be689ca19936b163634a48ec95592b2a64d44c2816b2746260aacadb8d2b2a57628ecc98513a650cc58d898b070a05d40b997391b364e3c80781e32c5232c4bb3898b130a274ca688ceb322234a48228d6b1af66e7caec9b8d232a4b4c5c59148b333078c43f838502d6260c0ba817313a612547a0856b0a126664bfb91d904464fe47b494c7278a3a14a955a27930a26f4d1358fba63e262cc9a898513a605cc0b5898333fe6deca7197c32f963f5c7a098fb326a26140b989d3263e262cbe582b721b64e3c7eb8031070a05d4b9c8d9b28026dec24a99ff0b66518cc5d81e328b642f41f183e12b46488ac7dcf3b1e1e5222911d2232bba10ac9285463b26a26140b982b721b64e3c1598c1302d62f3ca1292dd36d6627c6588c9d2ece260c8cb8be51f4a4b0c94a931f1316274ca688ceb20e267fc43f876d208a35aca768d7b2d06071c0cd984724f22e2c3479463228a10dc2239911314e63eab8bc76d24f95b1eb6392d3301e4522a00d935130a274ccff876d280235ec609816b179e509496e9b6b313e4c7c6b5898b070a4114be19b7b29a2260c8cb8be51f4a4b0c94a8ceb20e205d40b997391b365c5ca198b1b10be21fca76943121ca517cae987d71a024dac69491211d5e6644968929d2b2a4b7caec92b737d65d8a890c76d200a57caae9d935130a574c807912131c550c6dbd9935130a67fc3b6931f13160e144e9885f10fe5f2c87a82b310ad4dae4c280a7201e44864c281e3070a05d40b99185224254249b580312b660f84a185717ae2e3c3ca445717930a53b40b589832d061db4a9c94e31e7616ccb8b95f2a80364d44c2816b13064c7c4c599ff0eda12541c2817502e653b40a0819f035a54a47eb8f6d247a439413182672802516489495f2b6f74c7c4c583851e41689e64e8385130a274c0ba81732e72366c658938f02d6260ca76819b27fe2e2ca318437088e689abe1d935130a05ac4c199ff2f86538c98f898b070a53b424a9b7b21d23dbc8089669272a261c48d898710be54e479d96a10e1e657a9cac17502e64e52dbdc76d36f6250c21e88feb6f764d44c29b7b130e44e498f898b13a60e140b994ed092a4d74bd5847708f650242d992091ede40bc9d3942f21b64564c5d803103c64ef4aee835324455026c9a898502d6260cbe197ab263e262c23d838513a66dec4c3817322724d74cff94e3281226140b5898329c6262c7a0856b230a) (ReplayFast.packedGroup 6 0x497636b925cb4d32584d3455b3b3fe5004cd989832682261cc9a89852a723a9ca719843296251eaa9cd40133fe1db443f9557326a2614a9c99ff280266cc4c19341130e12fc0a18ea7126e538cad995292b7207848ad887f29625d54b1f85091d463b7c3988f3f0b9a5a5aa94c17302ea3fbca9455b390fe0e3449b8f47056e080cad99af0aa7367fca0099b30eda24dca9c889b11fd54e64c194e310fe24dcb1f8ea311961db449b88feab6758fc1138ea2aa5305d40b991592a523d040188f3b2b66143c7555341a9c64d043b695392c7d51f644d94b0b36766cc1cb947d131666cc9ad891524d551f6a00893733664d6c1c6876d11fd66cecd9898b122a50044479935130a51f40b5950134c966cec9a8985131251f424c9052a8fb5004c9a898528fa12fccd9898b111e2454d3259b3b26a2614a3e84af096e66cc4c482a508fe485cc9a898528fa12fccba9400a42f261cc84921706aa083c0208293006656f49198429267e6bd407e920aa8fb2624c9a89853366593c152940133fe51f44c5888f122a6a94afa926f362e11f4250849126be4de4bdb893928015edebdb95b903a25ac4483898729f226241aa99bb2e76450ca658f7b06c202f491856b19316223c48a85bf23ee233cd1f898336ce3a9cc13953729625ac40f0915b13061514325908f36125a72b58d4dd1e756a96a3e898b0b7e50044478989326a2614cff99b3054a53b40b98175092a6a9493a898721ca54dc8aa87632d624de4a7597b7263e028cca09b3ea8b314c4a2c531f930e609c3b1891513066d9c98f933d09f25d54ce385452cdd6d9e377888136cd59be4c1966f2685671ece38986a9d7261cc138763122a260c49a88bf118253ac99e84f92eaa151493499c78d16671c9a6919ead9746e4d7d547db26a26144c4849520a55ede0a197b6b36766cc4c589152802223c3b69698a63f260c34793452cdf446cb3759b3931264d44c29053094267fcd7e8983280224dccff99b328025caccff59b38dd2175428699b2a803500498f9935130a51f40ec81292d964704abb96d12d525a44c19898b130e59548a78fd71c9e66fab65d935263e51f4a808d9b025226140ec96cb19d6500424a942533fe304c658887f0eda53043f182b905660adcafe9ae9305a638c9898d292a522c2c2b3886321126a3c4c38c9d271e12dc2308b8b36e22f3c7dd92dd2872627c94a976720e24084873898b1ad66e4c9d398a7217a6e6c1f195dd278a58a4c88986125a633d494e9891264e32e4b2c8ca527d63404b0e960105ba4584918919705365d34b10940d29f542f624a99ff298250043f1947d326a261415c82b72a5260b48448461217950362c18b1aa0431db449f88fea9831db4cff887f196264d498f947d2a02366c094898503b25b2c6759401092a509460994c126b649bc81084c1096e12bc8728d291efa159ca068b0b13162e2c9d384771f762f3cc869b11364a50e4c4f929520e242f41f395dd2056261c64e976731266444c308cf5312232e46529389179e2c2caac856b0ace1db443f84951826465cba694fb163601ec2c1818b0d265e8c4a187a31e1e52c4c1185b328b249e4b419166af471254bd1822729114e269c48fb3323153063b69935263e51f4a80893f11fd624eb14974f031e624a85ed0bd044e5222a3ed40133fe64d44c2947d05720adca609577229e261c3b1885f35d15306a3e82b31a5264d44c282b7057254a4a0087e333fe260ca7196cb19d64c7c24a9425182632c443f982d31c64c4c9c78987193a6dc4a60935b21ce262c7d784bf096e12bc6cd973907c658a488f92cd362241c4db5989f2ece6444c308cf5312232e46529925179e2f62b9cd0bd044e52227d7c98b36e264d44c282b7057254a49c78cb1092a509460995b9213249c40f081e31716071c5e7847716363eec96e943917b258a4c4f9925259a6fac8388faf2e72366aa60c76d326a2614a6084bf127e23faa60c98328fa53044c5838528021f8c15999ff10fe638c4c39935130a0adc15c9529263e125493897952e7310f4b9c9757076269caa60d9ff056650043f1887f26261db4c9a8985056e0ae4a9494c1097e5d1aa60c76d122a5304a0099ff10fe638c4c39935130a60b498f917f300258ec1c292892e725a3aa3ed40133fe260ca719935130a51f498f849526b649bc260940d1316408423b84b71f8611248bd83a9095e57741d7997b097e40aa7e1d935284a4c7ccff94011306538ca3e8985092a4d6c93784c1281a262c5e792dd36d62f948cb8fc31826627c961902108ee34a425f8d9b21ca12bc25b96cb19d632c494a887f0eda41c47be856b2ab2441448d8987193a5d9ca4482271e1e42f4c1183e707c25774b4696072a2a502c8b395caad1b6444c308cf5312232e46529925223e2f62882d935130a4c7c24a947d26b649bc25f94a0a23f2e2c7dd540d912e2254a58947aa8fb260c98f8495326a2614727898b2ebe12fcbca597b88926f941f08495070a65ecabb898733c2453ca3e940d1f9a0104ade803324160584ad157958eda24fc47f5861931641146b58d7b30c234048ca92d331fe5e52727d40133fe538c98f8495326a261448a8e4f097e447a727c91512a616fcc9a89851c22393cbaf906721b64414d1f968d24f61924cfd568f8eda5a3a7d7d935182650944c58bcf25ba)) (q (ReplayFast.packedGroup 6 0x1284c9b54e1a9c65b948545a078dd2681ad3bc9870ec6217cd3b871529c23d947915a779e7e69dc9d94f23930e3c8cbac5571aae2470ab37cd6b2cde262ab48d539284e68dc8d696e92065412636a9048ad534f0c84c571387d25b5cb89586d9a024214c365bc9b0e26a2c704518f8eb2463c37494dd0a1a4ad439a9bc92e61522e4c68149028e3f3ca459a4cada305240a399e4aaef6dd45cd8b8b23726454c3459eb81365564cf5897eb77b63fcdde9834af8f1284be35535963625fc8dc9534ad972e2c7de9beb2e9a5b2c9da51c1a9ba3ceaa3dd4b128f5467e46a96d6a69b32c487b94511c394d0ea9991b9242559be97f92b9207e3e4e8d38f931f3963d6658994731e95dd68dc9140b76f5f346844e1dac0661c470e9bdf376d6dfe64e9b7eaf9b2f9c4c197cd2eea49aab6ed2fb1a2a345cbf596dcb2b733acb018d0932b55b7641e88372db953ae5e794eb1301671e68496f8a67b1db443e8f7ca63f24e4d1f91aaa9d746e4d3752c19d3a4b0278ecf1d1d396e7edcf8e9cad3b363c7b98f9d234d6f06b119bc0b0d7429cc355b0999d6580c684983532b66f06b2c98b13781656e675995ab07760ecd54596590ee5c12734c1db1cd163d665898f525a26594a285a65996261ccd32508f82e654228a1d59f1dde450ac70c77731c13dee96f965929975e4c8a1d2b72a5e5cee8d3903ea6832f9c9a09a64b6ff46e4bba5117b0e2580c6639bdf222d3826d449bc6a4bf0e4c15b925eaf0b262c4a99784ae374634b8d97d8b28b6514bc992e31c11511e6588ceb13126524ca28d15288e6dfc97a587599d6580c68492bf2cb2656c99f4f93a08a363ad37cd012c465be468a8d172fd64bd441b9a6f25e13e464bf807b1f22647c7c95a7982e605d4d3c57b7a5ee5964bdb4eb399d6580c68492bf2cb25ddccadd95b1d6661d2bbbceef36a64adcbbb903ead63580cc364e09a56e3dccb608e08af6f588c99f56039962580a99fc98b1ad64cfa9e3c87d278d6a96cd38620a45b1a7c470922cb2b733ac4c4962332b661d66589874b5eb241c481877521514c96992990aa9df2564a77533f9dde6d4c95b8f732eef469c822952ea35b44cc50591acadbb69bcb6e507792a641dc7f05a8b9c3a6f7cd4552fda5fa4f64bbb5217aece51447515a65ad366594bef526bb122659486b5bc19ece6f02751d69b30e23a8cd72904cb5e342148c65697a77e3cfc2e486889dbf363c7ce4ea3a10a39d2de0d2e33781413694e96592f26567cdae952f20996616c589777320d3ade1528e229e230adc89d5b239b1e6c8a704d52f234d452e7d59969194e452a70cce191c123c42758ceb11d6e661295ccd9525713e766ca8f9cb6bb364c95c552f9b2654ba96acd711afd4bfe6b792feaec3329cbb052b79b364adacb6d96d25a95f66bec92d4a0e341c496a52d1b2da4b42c7ad7d925a14b4ecb692d2a31b5f649694fbf9f7e4632c40d88123195f7ebef98f4a1af5f7c67b5891b12233da978d2f131596b76c659adc9e6742a47995241aa364902d16da2d12fd6ad6d5a898cb6b357bcdac51ffa3fe435a74cc4b71d31688e1cb9a229c0f38347035b7db6fa25fc58e94bd1f7d3afe48c8ebeac9f593c4c64e0b9c166d727dbd2c325296c96c4f9b2525293a660f28e98b70f143cdc34f5b927a3d6ad51d791354540361cb8495054a59ecbfb574990ee5e444264ff3854a6b048f1839f264a381c1648ff2b70f1254dc39749201a0dccac787a2b20f35ec6b88d7f1b2a641c7db57558f3e186aa94d067375156be25f9066afe724fcc8b97f2b45b260c0ed849700f668b473495af1fad4d068dc98e4b54740dc79d577599626394bba98aca48b549cd535241a4824912a98db312dae3cfac4ac225312a3f34a988f3ca35318ac31791a8a7b3362c6c6944d27b15f964c18be5232e5f92a1ec50f2879630e4c3875b318539a6734897eab670db40598f34a38764848c486d50c456b76bfd90e735b9394612c8e512385598e680908527d539467289662b7b33404dec557191b65b5ace6d623339a68c27f9c49500ee68b28b4c989070a125c8b48ff2b13b11e42459b6ca21325fc884989d03a603d4ab85ab5a64a6ad2d18d2f734616b9684298fea4d312849344f339e763cccc06547d9a123854c384e69815e39a28ffc9870846090c105828d23fd4796141828123c948368cd920cb7172e6cdc54f87a18e64847c34e81a5f662b497a5b8b971646e4dc55603ac0633d2a80c93f366166ce4a085d50c355b766808cb125f65b74a0b548192825202a00c2b92a4d68ae8029a2b1e7d569e6b895a69f2b24544854edb922a241ac56ccb1315a4502be2d7c512fd432eacf92e3219635ea76cced91db63e52c3ad6232df2511cc3a92f4b3ff17544a0850d35571ba430d50afa5766c9ace8ce9d2a4954e6a9c898cb76f69bcddb59d3b3a667448578641355569a63eb9a68b783366cde05bc9a9626f22928c47b24a154e63b699352a7267fca0099b3130a05aca808e81098224dc43f88ff1efa2274a3e4e81b26a54e44c2816b03b25004adc81411d0224544c58499130a05ac0ec9ae51fae5d7aa9cd5392802260ccd999ff1316223c48a94e31d4e59a449b890aaa7364d44c19401336667fc4c295392b66050c25f9aa32682261acc2c87b0fae6612ad9d4010eda24dcad9889b11fd) (q (ReplayFast.packedGroup 6 0x12fcd17885f2ebe0adc15c95272b72076c4bf876324f966becd7898ca09b33ac730977520e24132bbacceb1cc2514480acceb13124fac95f9015218d66be4c399af20555be65cd988b2efe382468498352cb25ddcb7c977525e93f0647c96f6b35f559467599af1a02326c60995391736260c8cb8be529ca3f045c58fbd364e3a74720989f2a6626244c396c333562f3c9da974d1cc241c48dc885f1a5224e486b956b12363a9ca708d6b295e25fc58e929d297a6454c3e977f1c123424c1a965931c63d948af87e91a2e588c7779b532cde4bec97a8b0b2281638e7de9b27179e4ed4ba691b917366454c3e977f1c12342404d94bd21ae35ac49c8d2931c64a6c585914125ea5be47779b532cde4bec97990c701d668dc899850f20f15b0ecd78495072e35ec64d8c132a72260c8cb8be529ca3f045c58fbd364e3a74720989f2a6612fc680956519d626244c38d292cb6246c82294af179e4ed4ba68e6120e25b0cafd90f5345e6914a76999127d659647b39b8b25be5dfc7048d092c4662c4dae9907207e4bec8d392f5372266746c79a7f20b650fab61c987123652bc3b1898310be34a4c71927d12fe2c74a5e96c31962582c3ce98c50f425a6443e9b3720924ec4a02862109ee3c34314862f304660dca4a56c3a08a35ec4c1919717163ef4d938be5179e4ed4ba68c9b23722e6cc8a987d2efe382474e8e41313e39846808d09306a53947e0953320e259647b392df130e2c2ca7598b1320e462cb61505b876635aacd7c9872aca6bc44c453d189f218b49e899aeb153262c4c3898910be1d8cc5499331d76416ab2dc9870ec6262442f898b2cb664cadefd96925e260c4def95aab4bf250c72dd5e71cb560aeb41982ab5bb4becb375565a98a5594d669adb131543b6c03956aaacb261cab290ed0ec6246ca579add298a262ad6ec9830db6191c9a485710ae666dcd309add0c0a697aab2d4c52ac958ce8dc897f163a52f4b1950cba84e5aa2ab2d5651316261c86bc88f2ad555964c39565359a40aad78c8770eb2217c3eb8856aacb261cab2918b1962326c60995391736260c8cb8be529ca3f049668d7b1ad2262c4c690ed1a522e2c8dc902b1f7a2c2cd7d84bf072e3c749588e4130d2627c5e7974d2ece6e2ca28977f35166bc4cce929d21ae6b94b2c9793219667349c59826b39b462c694897f163a52f497c99cd320e421497d9a5719da4acaab2c98b2aca6b34d6d5565aaca40ac4c3582793165fec4898f5b0ec621eca5798270b7e5374ae391bd24fa159ca58885d21ce6b7438896db1e624efc79f89992012411ca3b925caacb304ca9c8b9b131a2f3cd0e9b6b313e326c5f284bf1306465cd68898721da262cd9b8eb708fa5fecab28b1d27665dcc4bf8e9906e652f44898f5b29ca3f04a9990851af635a46948b8b295e46e4c138b0b2c664a948a599373516435c8c69ae5253a5964bc990cb34ae24fc676904925ee68c4a1f92b9207e469c7ce8d8f3406587c7098e9f22115596d6c887b102a20648de94b10e222254ab252d18a1e600abf4c92529ba13dc4bf967d29f943b64c3902b21da6b364c68397359943b64c390ed205558be4c1969f12fd43b687694c5131543b64c3876321da244c4479698a1db43b44c389832c5e24fc36d95af2ff65fa444a9597269143b6a62898aac5f58bca62898aac5f261cb1794bd21da462c6588c9b2a72260c8cb8be529ca304c7e092cd1af642146808d29298a35a45e79a1d36d6627cbb392d1253a49d458e93b328a25a6cb3196592f264b8c58e898d179e12fc6098d01193654e45cd8b8b23722c2cc9b92ab282e4abc86b99c7320d49d64c68495072e0a9493a847d2c9e6c1ca5f809b130656bc87689870ec65224af982272b1e44a416282c9223638ac92799d52dd958bead7962f21da54e44bf8983127e21fc4c387632be61edc286898d298a0e5cd8391c2ac5f53144c555afa9da263415295aea387244c4bf86e90b7e573476e91c2a1db43b4a62898aa1db43b44c3962f24ff263424a82a5044a49fcc438373013610ec25f839724da49bc163817332824c147658efca1db43b44c3962f131a54e44c19b3712fe1ba4d654fcb930625fc3748397366e3f2c1cb822512fe54e4d3f94d92cf24d3c7a4850130ce3e5c94d8f691d924752b17c763127e6262876d4c5131559e623f8385092a0a9411284bf34fe10ecb3c90ed29b258bc0ba8f891ca2028cdd894d31f8d4eb658e9b7517366224be3d1b930d13f2e7e597c72759653e4bf887f329d5aa681996a8b40f681c4c1594b930e1d644c4871b10be254c4c1994b20fa6e14afd94732252535429b91011dc6125493f95fb1306418c2e78f65072e088c7f55a3fb756652a9d9cc13276558ce5f2898317362e2cb1955e1924a5784d1f93790e2244d4b6891df3012608ca578f3f277e51628efc9251e8213dc8ac91dea4cb260c325868f0a6249929c5c9830b926b64374854b2716694acd7c4f9335d470e79f8717226247a4a678f2534fe410a9d9d5772e994ea64a9885f0e364ea2791c95b208d64de4bf94bd163a304c9b3534593061ba42df9345326e608c4489536a51b1ba4a3a51ad927246b2dc1ced537056a2eb4d9a8b2fbd6c3e4bf8e690136076ca7e9b0f2006548405f928cb18f6484c6390c6b4ef17544c3891b1d4e69dac9bd72b268a) (ReplayFast.packedGroup 6 0x66ae4c699ab3366262c38d8953097e16fc49297e921a26b349aa90e6b357260ccd9898b0e36254c4c699ab0b7e24948f490d131d64ecc9e8927f29c65374873527f931a25fc93f93a9299e69fa93fc43b258a090c38d8953131a49fcd3f9733092a0dcca6783f7312a14dcbad53b3b366262c2df89530e36249486889832766538ca6e90e6a7676bc4a9c897f17ca263425f8983232e2c749d98cb118266e7cdba8e41313e651c8c59b6f36f24b34cd9898b0b7e254ccd598eb0e3624948688d7b1ad234a46809501171658cc5859a6530e665b494e91df12fe026ca5e8b1d231632c4a9c91b91306254c42f92c51a522e6ca76945f179e53fcbf292df24d63424c1a96592f266d7481f91a71dbe50fcb11908533225faa8efd0673582384415c93552a4e477c87359fd931a12fcd53814702923f5ccfe593f90ee250439d9a69327e1eb42dc86290efe1e042fe59b3931a0e3442f84bf336605ac941927d296625fc9ee8149028e4a62cd9d2c5131a66cc3eb8f5924be1f843ef8983097e54e495a988712fd67f64c6925f071a12fc24a9aa702925fda7acd539130666cc3f087df256a3d64a628cea9eb354e44c699b31eb246e48c58c131306465c5f287d7179e32c468087e10fbe57ec1c684bf1a5225fc58e99fd108a54e45f2898d097e260c8cb8b1d276625fca5e918b19621f5c5e78d010fc21f7cafd838d182634a48dc91af30465404b1f9045092a6914cc892f0b3fb52f49d98f7d33fa540475b893f0baa4f1cb1f90491d7a67d4803862111723c5c46387b30f6a43ec81c91a9306e495275bd045092a419cd2294ed33224bc295ad47b127e4ad2cd9d9b3131a12fc23f8eb6a91726341c684bf2916537acd9d53910be52cc4c1927d10ae4b14cd99a8129da263425f897f071a6cdc92f95f52eaa11ec8ad90032a4256e471e9022b50366cc4c192c510be215c4c69539318a1e7c43e87a1366e3d64d988621208e18a44a59a81304a1e143c39a2a9c7b549c71e8e06a5e32e6c5c59915373e6dd4720989f29e64facca39b6f36f25a1c96996591ece35ec96f8983232e2f94c3e977f30e661c468496233162641c97d92f516164bc2c43d887248966ce6758c132a72217c93e8b1d36ea6dbcdbc94b317ca263425f8983232e4ecc5cd9b9f1c82627cb43897f297a215c4278d2937d66bc4c628d0120e22f3ccd994ed171646e4c8a987d2efe580c68498352cb23d9c802953917ca260c8cb93b318266bc45e78b9b171664548dc987d2efe580cdcf9b751c82627cdf58d011a1260d4db79b792d0e41c469496591ece32c47ac885f1db221f42ea894133fa435c48d90a91ad6412475d8b0b2fc24f7cc5694eb324140166bd90451c22419c96f82b92a4e4264a809427218e588cc58990725f64bd458598acb36766cc8228d7b35e22f3c675953910be52cc5f2898d097e260c8cb927d163a4ecc6098b9b373e6dd4720989f37d66dbcdbc96871a0241c442b887d318a25fc42792c51a5246e47ac893f200a28845c5991530fa5dfcb018d09306a59647b392df330a252ca0c9047323e56fa802d539127e263425f92c5200a252ca0c90472fa656fa802c93f2b9a246ca80885f304a4014d158f3f0f0e3aec78f9759350214cc7939047319e3d542bc93ed1332451cbc49b4eb243567cc9092f51dde6b72cc2d539130654048dc8d7b179e33aca5e919717ca217c9628d2917365fac5859623315a6612cd9daf1179e33aca9c885f29662f944c1919724fa2c749d98c1317366e7cdba8e41313e6facdb79b792d0e3404838885710fa25fca5e884f258a34a48dc8f59208a66cc36a8b8b322a61f4bbf96031a1260d4b2c8f671d0225044c684bf21e664848c49943207224847aa9419118a5d0cadf5943928243ccc9097eb231240e4ca18921118a3d52740d6231f5a435c6b58eef16163a04b3759b3930654e4cd9850b33fa6124b1f8ed531b950664c6849521ca41dcbe582b722b15faec128d152fd6431c979941927fe572c7f3c0331fcd51fe783838328fe683ccfc572d931a125c1c2816b12fe6d340ed837300f639a4af18f05339e4a64b9680ed1cb612bc23b919aa58b4b148158986a58b261c3b1898d258a68fc4c692c502d612fcbaf89872aca262442f9539071a4a0c42786a90d5a1abcd108989131a12fc0b5838d2506261c42f84991fc24d1cb888fc1280d68feab28989130e262c38d895302d612fcbaf885f34422494d1f52c5930e1d8c4c39565258a262ca9c89832ebe1b6c323898d097e2624cb099ed12fe64cc489893f0a1643f4ca552c5930e1d8c4c1956513124b143ef975f0db6191c4c3885f26da50dcacb86c320a216cca038eb532614b164c38763130654e44c395651312217cbaf86db10ae4b144c69b372eab1e84baa52c5993654e45cd8983232e2f94a72975f130e2c2c78e90af1c824b14ab2898910be49f4c448b1d12fe52f4be399732a66213c2b8857310ae1b6c6758d291962644c8c588771a0241c45e79b9d2e125144c388d09306a59647b39b91130e260c876975eb72335ec82292df349e35acbc99b5d207e469cdc88d8f287e588c68a8d17107a51d4dad575f931a261cbaf898b34be5d7ccd7816b2aca12fcdd598a8b4bf244ca50575f930e5d7c81553b792360e149db9a5f12055d7e4c39565131266bc1c6816b0932))))) (q (q (q (ReplayFast.packedGroup 6 0x6604d3f82253582403424a8e591f1200c498294df23fa3e5c79e9867083e38dc1b08371260d69364c684bf08466ca4d26508593124b14b178243131a12fc8428149028e3f5caa989832ff22634b1784bf210a05240a38fd72aa6260c4c489391d4e4d7c96299fd2c5d4d7e4c5891512a6223c9af937932823d0cdb057f9b4fe67f411284951fb25fe4711898b29da06b40cf937921ca24542df945f23d23c04a1d8e352b0155c6ab898c6a10b54e4b17898d097e4214cc08f6f361e54e4962898d097e58bc8429aa734fe262c2df824329be52444c489531e0266047b79bab1312254ca76945f2a616eaedd595b922b654e449f967d2cae5ba2d87c98302d66c3cadc915b359554c649f9501299f533ca985085a10a4b14b1782433356263425f842327226ec421f979b13123afc4c6962f2a726cdc962842304866ec421f84bf27225a7c9e38287051225fcd8795bf013669e481895f52b72539c8ad8f5301de3e3485090471ed253babcdc98302d65abcafa95b908f6073cd71979b2b460d848bb91fb2a2200cc94c923923fe545c07c951ea10b262c48a888f20d5619697498652b7d58beb17876d127e53144c59085111e3e52842d9ab2c5e53146b4898b2a7232c464e8c13131a12fc152955317362f3cd0e9b6b313e4b14db892951306465c5f290851a0234a46bd9ac128ba33b4cde929d17166e2cb658fbd2cc66c9cb2c95d92f265144de492e330da641ca1f9bd925724f64b4e562f931258bc4c58953131a12fca9c99eb02d6554c15b82b92a4e56e48ad81db12fe21fc286876d127e5cc4be285371dc255647d1908ab3d758bc4c4898d097e54e44c1876d28ba419cdd58e110572549ccf5967d9316254c2df891522a65fec3b6909922fe59fcb3e982b36924cf4762884ea8bb262c4a985bf122a454ca80893f1d7e1db4a76945d0c521724ae586210a66417aa2ec98b29da5174a2f8f3f0e3244c48f48f2511de23a485c9042ac5f54e44c4898d097e58bc0b584992aa64a0c7f082b70572549cadc915b03b625fc43f850d0eda24fca449acb2e6214dc7768edd2eb63bcc7849744ac5f263425f92c51e2258bc7c495270572419ab17d2c5131a58bc7888989335632746948d011306465c6098bcf2a722e2c7de9b2717ca4ed4ba69b8b2efe656c6bd904519d632c4a289bc917366874a1c989f2d963424c1a9659316212fcd9290711ece4b7cdae8f73234e3b7ca1f8d6b12a624fc3b697af01364b14cd58c9d1a5234044c1919718262f3ca9c8b8b1f7a6c9c5f293b52e9a6e2cbbf995b2c5e35ec8228ceb19625144de48b9b343a50e4c4f96cb1a1260d4b2c98b1131a12fcd9290711ece4b7cdae8f73234e3b7ca1f8d6b122a16fca80893f0eda108c743898d092a35ec6588c13179e2e2c7de9b27276a5d34a288d0119d62e6cd0e9439364a627cb659071131212fc206824f23664564afa90312b723f6423b847b2c52456caa2987128ea55e468497752c465964c588f6725c6641c97d92f530626e2cbbf4e87883610e474394bd131234044c684bf258a54e4a7691592b7e654428792f31af6465c5e78ceb131234a45cd98b1320e6d7497d8f7325ea469c76f943f1ad6254ca2f8b0b1c3e2c7437497309d0f57d48bf903108ee11ec1de942d1d0d5ebe4bf86e910fe1434b9897c53692517caac97ae9e230924788562f931a12fc962962f0292051c20c8fd7092a44ecbfb562fa58a2634b1782030492382ab17cc13179e260c8cb953913122e2c7de9b2717ca4ed4ba68ceb335632746589451173667fc58e99151c3a6874a1c989f2d9634046849835364a41c469496591ece4b148dc987d2efe656cb17809b278e540449f8ebf131a12fc8228fad26c654e449f85d52092026c9e3950113123afc962842319d632c4680898d097e34a40b9817522b23e7c7a095bf32a210e486692f320665a0c0e381c52e7a59ba9b1d5f522fe40c4adc847708f6456c0f293632c523e1c285966fb0624bd497d95a72cde4cd4afc9652b3571d8ccd5898933664b14dda898b131a05acb6284bf357e4b9c83a935b07460e94a93915521b645fc3c3948eb76b6ed44c659b3a58a66ac4c48983336656bc96299b3048666ac4c48423291556be4c595af131624944c1898d097e4b148cf888f35fe681c15283a3074a104cd3699e512fe53749a25a07931624944479aff1306467c2ea84bf26660a94a579a6d277e681c4bf96d12bc24ba48ac9b16ab5f56bc962898d2b8612fc1cb9ad1358240347c492e92196609c4bf55af931a2624ae18397124a260c25f953935824034ad782a5366e6c1c24a8f8925d256fc4bf8fcb0a1e1ba447d861ab3cb4ba4cf251f7a2b23e2497459b3aa72260c4c692c533562624b6299b3131624fc8fb918f12fe26341cb89832ff64b141aa84bf201a56bcd838f41006256fc7cc92910a1e4994beb51f7982654e45cd8983232e2f94a7299ab131247dc4c68397179e6874db5989f1eba4a546bd9501336635a44c5918b19624b148dc8ced097e34a46809ac1201a4214cde929d17163ef45859b2737165764bbf9beb2c064facc369659287e3bbc971990725726f647b991a71dbe53fcbe4992332a22c6cbf251f7b36666ac4c4898d072e262c49292c52d8a12fc4a0888f201a6b54d8395bf22aa47dc287877d237566cecd594c51311) (ReplayFast.packedGroup 6 0x5c163eb88771d4e226c45e88c92e0a69a479d96d70a924fca853d53923722e6c5e790a716166222a3dc93f2e3e538ca448f0f28f54d56a9c90af2372304c5cd8b8b179e4d54958986aa6ab54e4a0090af17363a746099355179e50e4d92989f131a05ac04d8b8b03b66cb4a7e8d01297a540465891b919d6262469494f320e26cfcda4898b1ad6411494e9787193a509c86393eb2cb2567c95b8f73234e54bcbc98d7b2d3e2c745859968af0f54e4a0090af17363a746099355179e50e4d92989f19622624a8094bd131a026c0b581db365a53f4d9f9b49361235ec5e78b8b297a54e48dc8c1317365a7c58e8b0b32d16d265e78b8b23725a54da48b0b1e7e65a4d7e8b1cb613262c6b59045222d6cfe6808ceb2a7250048578e9d18262f3ca1c9b25313e32c4a799071127e54043b68989131a4b1469498732c064afc68496591ece6cfc6bd911536123274bc3942728ba431c8229bc0b6132624d849875369253fad9fc93f0eda3afc6949b3f0baa4f1c99f95712c454d56a9c893f232e26246098be526aa5b4c585988b2e9a4eb4a448735259d622ea00898926aa4654c45953935b6262c8228d6b20563274609919717ca53948578e9d36d6627c7ae92951af632c46758d2929e6514473a929d25be4adc81f91a72a5e5e4cb2c9b8b31fd4d56c45953928026b6c4c590451962304c8578e9d36d6627c8158c9d1ad6465c5f294e51eba4a546bd9501222e5d345e793b4a22f34046758d2929e6514483892bf1ef74a747bd5b8b979e3d6c4c48ebf19d66e2c88b5115a6b60e1488a898aa8bb262442f891b131a1254a9c9501131651744a997fb0b7e1c6c9aa8895345e6a6477497591e763c9c27b98511e7d4afe6808ceb13124fac95f947d25e5622e60994012a725a7c58e9b6f36ea6de4dcf9b6b313e4a5449f85d520924f1c5f2876d13123afc8cb898d311612dc257997533b26e8464e8b0b275a5d34c57896110ee5c1439d96d322d66e0c854588b98265004a9c969f163a6dbcdba9b79373e6dacc4f92950eda24fcd9f8d6b17ca026c6588989232e33ac9628d29311621dcb8291950fae528cd34850f2cd62f3c7b093b501d25d34ba594f3328e4b4c94e919718265a7c58e9b75276a5d344c491950eda24fcd9f8cb119d664fcdc58c9d2efe580cc1898ff2f6d622eb4f8b1d36de6dd4dbc9b9f36d6627c94a893f0baa1db4d9f8d6b278e2f9465889891d7e465c6758d291a0255c45e799bd276a4a74ba694f327d6596499f96231a12580cc45977eb15f54e449f85d520924f1cb4f8cb113123afc68095710eda54e449f9b3f1ad634a467599bd253a6e84a50898b0136262475f94f328a24facb2c97772c463424c38960d315e603cb9e98371eae074cc01850f226618848a285ed0be2541aa00c98d28024d6c1c6898b122a41aaa00d401131a12fcb17898302d66afab17d539258a5004b17893f366d6406019829332016cde4c695c3097e6cdc8069ac12b7e47dc2879aab12fd58beb179401360e5314a005b07931654e4bfd89152a0224fc3b68877131a4b14b6284bf201a6c1cb3d9ac129523d04adf86cb2b8e143c42685f92bbe40dc7685957a2b66cb2d51c93f354550064c6962f2802655ccd584bf130605ac7fe9539127e10ec4c184bf3302689415b82b905ba3dbc86d9527345a4164b2b59abb356262c48a888f20d566aecab8983258a5004b1799ab131a05ac25f96af0846090c92f95f52aa60ae417882dd08f6549c9c89bb12b7210fc0e79ae32b4653e491891fb018202ec84c52a592fe2c74a5e92a4b2af54e4a00962f13121f5c4c684bf32ae59f4a0099fd258959f6b3e898b122a254c2df9501127e2634a76945f2f0a69fc78094ceacfb59f40a481471fb15006a0095391306263425f816b2aa60adc15c95272b72076c4bf850d22b612644c48fe12c5e21dc3b6893f3596441cbe290371dba3bcca585401aa7258bccab89890fae263425f94012a72540449f876d13123afc4c69965092a35ec8dc962f32ae21dc658919519d666ac64e84bf18264b146948b9b08463c448228bcf171652a4d0e92b11f7657d48338fe1310261ac15c82f105ea0be4c4f9b2537d65144a938e752b72456cae693dd1fe22f94a8a89890fae4b14a9c824f00624904d5155159c3a3f5cc7f95452cb23d9ca8a92df131a26247f08bcf127e46e48cb8cb1232a33ac609917f27ba2f94c3e977f30624bdcb1198b136ba3dcc8d38edf287e35ac1d995f92a925fcaa00d45d20ce3844a00967ca7bb4f749dd9af31dba441a920c533248152a649f876d1eb621dc96294ed02d64564adf850f2952507c40d8819257a57a2d51cf412b7e143c30d85cf35456596b17887713121f5ccd5898d097e4b14a9c9a6932ca67fc4a085d512fe026c7ee8f5b1d7e1db49d794a32796143c95e95bf2cd6400c7b08fd701d2554cad8989b2b72408c20c80c501824d5ab35cea733fe25fc2ea896122b659acdab85491e65626e4b094ed22b257a47a3989a9fbb54e44a09a69131616fc8cf8953111e3f74d988f3eac5f66ac4c684bf258a58bc121908506aa0a94999964f35a24b14cd59085131a0a94b179333349a262ca9c84bf2aa6260c447986502925b447c497f712fe6c5c25086e92e564c7ac32d539258a58bc842898d097e0a94aa98983127261948065ad1b5a2)) (q (ReplayFast.packedGroup 6 0x514495298e5379263fc9da96590e765ddcb6f96232e9e48ba9dacd7b208a4ed27e4cfc9215f54e48dc8ea518262e6c5c58fbd364e4ac48a64fc99f9254e4286887f280224fc3b68c13215e3a9495d9b651e3a5494c4f96871a0235ac4c5898319d626244c68d291efa15ac2b38ebf20566e8447f94a1193a42a47308d7b20e24114af9929d34724b7c95b903f234e54bcbc9965927d66cac879957935a643f2af9c98b208a34046b58d29196257ccd0b904d361143de5f38b9b171655dcc8a90f69f9325fca5e8ea517ce304c7e48b0b17162f3c6098ea52a722e6c58e9b9f36ea5494c4f91b912fe52f45f3898331ca5d84a009b6f36ca5a1c4c6816b358a3dbc6808d6b131633ac9628d29127e4d2c815964520e2327494e8eb32df20dcc7829190a59b34a496694f31ef54136757904c9ef741c49f58f7aa087410ca1e87a89d4b5004a9c8ea51312482c4bf94e3319624542df97fb12a652244c68495044a5ef4a9c8225131a1254a7198cb258a0e14d3c991d13a60eb41d983b52452659ca6194dd0ad657ecd748f71303e4c44bdc5a79844a263424a89150b7e254ca718385323a0fa41d995f534f23d04b2990e72a055ef68a994b112fe1ba449f97bd3596653c88a946f1e025522c8ec9150dd224fcaa48907323a186a752d539241626244bf94e31d7e3a94a708d6b131654e45cd920b16366dd4960898912fe5224a0091b919d6304c4c68d0109325dac6bd9a39070a411411297131eba6e7cbf84f5db13e3d7494698bd17166daa9dacd291cea63fc7bd576b9d4e5daadb5cb0b20b95386a9c920b131225fca718ebf1d4a26344c5953928022624905897f29c241141c28d7b18262c6cdcf9b6b313e2f946b59b75258252248cb8ceb1a02089424a97131eba5d345e793b49d4b25fc2a5887b0fae3a947ad86e92a0224fcb8f850d251a5ef474d8ff11e761cd49fe881d1e5a3c8ab89cd151a2e5c4c41e8837127e5524a3790b0a9c3538c3748ebf1272175475394e12dca6d9c7f492eb216259a49438f65301a46a48d593bf0a6e5cac2a0924912b251da905d40124165004db892c529126de4d9e8eb1276e01ec11283731312263424b87d72a723d6c3b6893f0a1a4324dd098c528da60da9dbc98b131a12bc92f5bc38ec66954de193b69ebb3d74cde590181d66402cdecd292d0e66f292fc98d070a026c92f8e991c1a5cb2758c98d367a12bc25b9b7913162624db895391eb6522475f89391d6254e42ea904912c2076c3eb809b258a0dcccbb807b1f22578cdca95230c5a18a4af680ed0cee646cb3387331eae5bcad9edb7903b626340b58d6b13162624db8919501364b14a449539237233aca008c131a522e6ca7e9b2d1716071c5e78fbd25626874d939881367a61acc4f96871ff62624db895391d622634dbc816b13160e14b5781db2912125cda085d51272026ca7e81c7271a599c9624ffb9af6125c1c290451ff641dc8b48c9d1cc239d494e92df256e3dcc8d3952f2f2659649f5961d2c02497c11282b91d32432649f95010fae1ba443d854b0a1a4a34d6590c935e619ec9f8945f2d2d45a64c4891b10be4f44a3891689d6324e43748eb1235a3dd47f4857d3235599eda694f903b6026c1b9807b1c4e3e44af199cf1e0e18c4aa3966724195bceb79881ca5d724e4a7196e52c7d6de66b5898b13126dc48ca92c529124664a9c91b9232e33aca008c1317362f945c58fbd25626c9cdbc98691d3a5d34975939f2d0e39a4609953917163ef4d939b7917363a745f291b936e250044c492b130d24bac9cf91972e9a5a1c6b5898b232a52f46758d2931be65d458e8c9d16163984cb18e751c124a74c7f96592eee588c97b8bcf228139a66bd904532225dfc5e7987cb37b66f494e92df256e40fc8d3952f2f2659649f58e691cc164466949761322239d494e92df256e40fc8d3952f2f265964c7f8e091cd340ac64e4e999d320dcc04d8e692bc63ce4add959caed724e4a7194e12ed56dc6a9c91b918262e6c5e79b71215e62d4c355b71aa725004a44876d127e65bcd6d9ba129422f3cd0e92c51312026ca80898b131a1254979904520563274db88d6b06e6340475f8ceb182634a48a1807b2ea24eecafd8b8b35e663147dd9439313e54cc73099bd27d64a74b2c959f256e40fc8d3952f2f2635ec2ea93c7209218849f698370bda17c488e514397ca6b6c6b591b9232e33ac6948b9b343a6dacc4f95331cc266f49f5929d2cb2450cacf9623256e342481f8e09234e5dfca97987d2f2635ecb4f8b0b3111482e49f876d31314bce11283732e264bccaa48033052600fc075920b20f242aaa44d4012a721db449f94892a722e6ca0090af1d3a24fca80876d237226246099afd20566b6c47f8c9d161651ecc448b1d3102627cb828d7b214e2f3cc3550a793164114db892951ad62c2c4c49195297a32c46759401182634a4a9c8b9b29e639d494e92df256e40fc8d3952f2f265964c7f960317162f3ccb45afdaa725004857893f0eda465c4c48c1311fe6bf4ba6947b214d6bf6a00953920563274db89adb2a0232c46099afd280254e49aa902b193a6dc44c684af096e2e6c8578e9d2372304cb4f8b0b31126204c4f9295315d6bf66bd9afd215e3a74bf85afdb13e4a54d84548992fe1ba4b8f948935fa21fc286928d2be2474ca588f0f11fd) (q (ReplayFast.packedGroup 6 0x470a936c98924da439442f98c2aa536a744c682b30eda125449f9528a20f0acc05395092d7a602c94d897f0dd21434883910b1dba688c895521b931a24fcd4e898302d6125c159876d2a515346a68898b127e1db4c4c510f930e00cc887921ab51b0f9cd465bdba9da6f6acabd47132ae51d2bd3c97f2f4e15b43b787692f7d6276c4e898ca02754e44bf850d20263aaca58955728065e4476b8eceabcf125c1c295e7374a396abbad7751d5e4afadccd4413732048473c5bb7b76e588ace7c07b339d555e43f850d2aae543c39894b1200e52048e956dd9a0233ac4c48c9d36fe4bd4b6e5a9db53a5004d6d94c5131550063b6893f28026a74d6689830c8e1b6c7f097fb333d3f86d4e94c513156a76a008989353a3f8292fd0dd1e713f867f0925f26b64d6292fcfe124be1db449f898931da5b4ca9c9401206e3f8447f8ef531da4b148cb99a70d5a186c287897f03b6026c83f898d24a205ac03d99cf34b23cec7b0837505c60becb5f943501da56ec71294e71e7a67e47459218a4bf6b6c4c550379fc240dc96294011312465ccd3925f31d940ded6d898aa4bf2634928897f03b6026c03d925f0eda24fcb6998530e6a40dc82196df0a1e4eec7b0837505c60beca1a95bb1c4a43e479e921984164862c76cfe135b6262ca9c92c5131a49448cb897f334e497c3b694011fc26b6c6b58cb1208a01ec6808b9b163a6e7cdba81db013652f46bd849702d633ac4c498f323721b0c5c59915310263b4a9c91b9163a6dd45cd9b9f17166454c4092c5131a49448cb897f334e497c7f0940120563274d6d8cb1297a35ecc7986ad16166974951939f252a6c245e78faab1db63b47be986324263b9caed97ed198a2f3c9668b0b1f553f868cb898d092e50040b58989097e0e5c7f086c322a6193c2d99a5b12fe465c4c691530b6650043279539072e26240b584bf2506125c7f08e110d863ff404d99a7258a59749c29adf08766d34d539a392596396c0d18fe6b5bf1db449f887735be441c2878f3ab4b7262c44b9a5b0a6e198a8a9ce112802465c4c6816b092e0e5c4c484bf1fc2454c70889892da6465c4c6816b097e3ff41cb99a7092e5004962959731a63d1ca93843b369a4914d538e5b1c62068cab05527927e38448cb898d02d612fc7fe90370a1e3cea8a9c98b122a16fc8a998529c2325fc8cb898d02d612fc7fe8497072e26247f081db0136669ca0092c500f6673c70882b90eda24fca9391c7351e07147ca898d02d612fc7088ffd0572549c1cb84232d5e6c748df93c51f3d3e564c589150b7e3e548a988970d86565c97798ed1efa3d0486e992ea78b4f14093902eb34f2624a0099a72f764c6ac1dc5730ae257bcc1d59a793125004d4e897f232e263424b953902d6076c03d99a72f7624e4a0089891d7e6aa482596e32c861db4cf4935937420f447be933d119222f494d88712172686cc1b86a72b0d5eee4c49401353a26348cb816b097e38447fe82b92a4e5004bdd8497072e49c44c492c52a7225fc0ed91c700f6673c76081c51faa43749428e911f3e46fc86f531bb3d25b4adcac49900f665dccd39b94aa3b15b4a8e887b2636193c98995e49e770bc4d2c4ecf9d9e198a977d2ef1e75465e4c494011306191c36d86c3232e254c2df99b526925fec48a85730ae2634cacb8f65336e439c3899609366a51ba8cbd539258a50046758be51306465c5c58b0b338a2c744bf94bd1f7a6c9c5cd8e9d35ae46e4dbe9771273e4a94b8498f32d0e4144d549117131246544c58d6b2056327473093b51c122f3c9555117aa72260c6b5940117163ef4d93919717ca2e6c74e9ad723722c2cce29b7d2ee24e7c9529709258a63ccb439051355235ec4c59045222e263424a838512fe52f458e9aad19d62624a80902b25e6327473093b5179e67f2928c35d085612bc92859fda556382288bccb12a0240ac64e9116b5531b6c32393490ae215cc7539aa8a0a34b14a0098f32a722e2c7de9b271306465c5f28b9b1d3a6b5c8dc8b0b338a6df4bb8939f254a5c24b43897f297a35ac4c589891a524144cfe96f6a0a3671458e8b0b2372465c6758989173634045e7905125563b046bd904533fa32c4df596032a0261cc8388d09218e405494e96232cb24b7cc5856f793065004ce2897f127e5bdac58d8b1300f50fcb9ddb5d1dbe5cea760c6db0c8e4d242b885730d86175449c8ec11d4e601cb1f86232cd23d94d4a980d0bda64c2b7bc9832a72500436d96f7258a263425f838d2c6e6a8cc2a8647092a3c44a0c97f722b2517c17c82f105723f5c79f95271e8a55147a7872f1fca6a4c287850d23cd667e9a4999f26716d564c5847f2aea6d54b1e550baa166384ade5401a80242bca629adb131559fe31495cd2cfe5b62857d40135b642bca9c8b8b1f7a6c9c7528b9b1d3a54948dc8fc9280226249588be730d24e7c6759af110f6695464e8e610fae4c4c6099b652d0e46546b5898b130626343b6893f2da66e0447f90a9276a3824d628bcf2a696b164c1816b358a16147b79acab5e326347528983093225fc0ed816b00f6618c04d8c1317163ef4a9c9b2736ca2e6c74e952523723f24a00898925622f9cc34939f2d0e35ac4c58ceb35e26d34b139bc31fca52848f296cf36d16bc64bf94bd163a46546948b9b19626fac3b6893f35e239d464e8b0b253a) (ReplayFast.packedGroup 6 0x5cfca76978eb25764acd4e89851316413cc02d8051d423aa472dc57132f9682ea898e08b4f76a744c28045013269eac95c98713120d54cc1898d32560e5c24b843b130e090c4c4820f341664b472d592b931664acd4e89850d865c04b62902d12fe263425584b3072e125c4c394870486102420b891525d250b499595a9313a6294a7c9b8f1f9964ae4c68397092e2624cc18987290e090c1aa9a9d130a5f44bb2992b32aa6c7c872847d131600c42df891523fa1b0cb9f99b723da427c318915b12fe640470c9b412b4a6e64add9650b3076a744c299831ee22624d1a9adb33d24d6c4c6898b2f1a1b0cbff59839312660cc8494ed2f1d64264c39983084626241079aed06aa2634c969909071a3dc4d4e89852f1e05bc9958fef1e8e617ca09904f2b2e4712c01c1d53005660e7b8998313155e9e4c68987353a2614c9a894132ba5e9a7b8da9d130a64d45cd89871ee22f3cd0e8989347a0d544c6992d070a11fc822820f254e35ec6588ced193a3044d6d9181294235ac4bf8b1d2d9e2c2ca5e9b7531e240647e297f11a5246e470a989f364a61ac90b4f71a54e6b6c4c552a7931a261c4c48355353a26141cb92a7347a496cc84992d084653b40b78fef2a9a617ca098f712d8a5cfc45485f8a54f262cd4e8989131a261c49f91810eda25fccf1967b2f5346044bf8985092e1b0c99c8897112a565cd0291cf2f9e5ea2cb4cd69131635ec6588c9d130e65a495396031a12588ca1f92b9207e469c76f92fd1f395ea6bd49442b53b6a74a9c84c1131954e6d4e80a72a722e6c5c591b91f7a6c9c74e92c124363abc7a693e10c5216e4b52868d0b925b5cc2a9a21284e51c46098b0b0d961b249589881313e4b0c9469551131a53f45f298692e9a5a1c8e48d0130861d8c1b382b319360e14bb9900b179e61f4bbf9a892fbe5f64b428939235a68dcb48919f245a44ccd99897f163a456c3758d6b20aa143c67592bf297a6cb496d95b320f261c48a094ed277257a47f28d0925ea5994d508f8932895a1615985c90c520fa4b429be5127e111421a95cd21623c0c8ad92d0a39354e4d4e80a724365a94b6b98553442509c9469551131a53f431491c909ee51c4d6c897f06da5aa449c9a372266456c2879bdb36595aa69469a9d2a72486cb52985528e218a48e484f72aa2029cb6b9a21284e2634a7e9ad912fe0db4b54868d1e9a0e148f094ed2786069cdb1921b2d4a5544b6b928d131a0fa44a19be4b6c73c0c28795b320f257a47f280ef01da1284db19b41086a539c1599638a3c31b2436585c90d1a4784bcb915b13125734c9d95c90c92196c32c8fdb2a356b6636486cb0b921a3431486e921626b64c9d8933127a12844ad9b010c92196c32c899913123f6c40f951aa9fb05aca7e91e112fe05f40bd91ad070a0fa4a205551a51a6154b529a9d131a610caa8965aa51b54e490d9855284e246cb5296d71e9a6a74053893f251a51d43ad8f0322b640cc287905d12fe24fcd4e80a71206104c20c836b1ec2616c9b496731fc9417690d953930aa68846098b9b17163ef4d938e9d23722c2c9589881313e32c4b52928d12fe52f458e905d328e5b5c49f8f030a1e509cd4e80a728ea40cc375995729da462c96092c3252a18a48e484f728e21b2436585c90d1a4f847a6898b1ad2467ca2688eb11ee23c4b5d898d207205ac5f29633179e62b4c399a6531224be4a9c9a9d014e5a94c2a921b32ae26340ba816b284e51d48198e5329da1d6c49f9106a5f3326c97c98351e6a263449f98571af61d6c48d99d310ea4634ca487ad25b6567cbc982270e6a6d74b298f730a92469caf4952f0942103c1ee4f359e6a26248968f7eb0ab61544c5921b2a725a94b6b893f1e06143ca3a915b251a25fc4c68987353a0e141b5980b3216616c8475855a4365a94a9c9855251a6a74053898d12fe24fc4c3967f02e605d4a84980a9e6b456c4bf836b1ec20a8479a80eb24d23bf2b52c98d13066a740b5921b0c52029c49f96a5365a5a54ddc898ab667610c4c39b333419486e90d9a9d317e554c4c68763308655444c484950566246ca57965b10be6304be594ed21ca5252aa8c495353a0acc05395512772095c7ff898b2ff616fc83291e3264a3fcca9b8f43238225faaa9d21b353a261cc21898cb17f486c4c198bf353a2634ddc82b302d6262caa9999b0b7e63ac4c4955125ce095cd5a58bfa4366a744c398431319472648d91c8b0f3250cc3c9b68a43754e4d4e80a7127e486c3b698bf30f66ea4b5e94ed2a7267fc4bf893f0baa41247539a9d30f66cc4053876d375e2634159995d02e605d44c3931712364f1ca5a83431312596cd3b923b292a3afc1c6868f22ba44ac4a595e93092425429f96b2ad7b2634159817302ea5af48158986b7536ea4d4e898d0566419add4c98d127e6a743b682b3092a6ea2c5fc983375e6a744c1893f131a0acc24c9ba9317e6a744c682b313061264b66921b10fe260c24c893f353a029ca87994d37726aecb23898b082643942df917f20b2404aa87d50f0f4625fc287836b34b162fe90d9a9d1306029cc5f897f06d601ec9dd94a2a43754e449f9a9d131a486c15984950eda54a4a76816b02e605d4883898730ae49b4a9c893f353a029c159876d220e261cc2b849536620d248299ad529a2262c8729a41296a4c8c94d897f0a1a)))) (q (q (ReplayFast.packedGroup 6 0x6c56c8b9a9d300a262a875da9d130a1b6c4bf837300f66a744c2915b21d6558ccbb9b151cae55fa8f6da7b23d94df624c9a9d130a4df49379a09261605bc0b8959734f65052c47cb1d1736304487b988eb22f3274d4e8985130e63cc60899351736645c8c08b1d373e6dd4d9297f1313e54cc5e7902d23a225fcba89045232a46646bd99c319d62e2c8dc991530d63984120951332226b6c6b54e61b38633acd4e8c11130a64d45cd991723022c74dcf9b75364a5fc4c4f8c9d171664545e791b930d639844c398f32a6640b48e8897f2ea24654ac6864f0ca259a4c4c8d6b34166a744c29935322e670c67591d1205a46044bf9751232a6c9464e898731e630445cd8b1d373e6dd4bf8989f2a662e2cc8a8bcf237261ac730958d31aa53b44c69a39092e25fc04e836d1c52261ccf094a12d9e6da479e8fe500de4fa4839964126063ce2d05da0b27694c0e142828926055636d4e89850d862634d1c9935230232744c38b9b2afa4c2c92595131ad6456cd449bc72b1a4ed41a59bb3109661e4af35b25b22e6b6c4c55917a3a26a74c8b9751230225fac8bd1d128466a744c2902d0d86645c4c54fc598226e7cbee989f1cc24b5c5858fc4b11f544cd445b43897a6d0a8e8d9c3205a6a744c29935182247448c08b1d36ea6e7cc479a9d130a4744c9a9adb131641145cd9181163a6e7cdba897f297a32c46bd99c319d640b464e8c11232a2c2cc4497f1179e627cd92976716166b6c6b59181163a32746088b8b2a265c0496b9a8934ca580c5f3971b31fe6dfc96d92f725be6524a65588fafe22f3cc4f9b25353a2614c9a8b9b1af6460458e9b7535b6262c8228cb1193a5d9c6809adb1ad6460458e8ceb130e30445c591b92e026454c35988f17ce5144df58e1d2e36342496d92df256e40fc8d3952f2f26652468b9513288d6c7e4c683970492093c20a9b1eaaef6a744c286c310ee6a14d5c876f0ed25d728e8c98d196235ecce18ceb205a6a744c2898731e63274c9a8b9b18222e2c8dc97011f7a6bec5f399d1313e54ccbb391d112fe2c74a5e991521ee55dca289beb2e363d9c8168c9d353a26144c398f3182264d45cd8b8b1f7a46e4d7d970133a2627ca998cb12ece670c675898d23a22c7487b9beb28a25c6c4bf94bd17ce1b0c6bd91951616544cb0198ff322e262c6b5904525b62f3c96f9b7f25ee6524bc99b5d207e469cd938ede9ecf3404bba995d1a5259647b39695208a2f3c96f934d1a122c2cb6e9a6f2b4e4b52b4acd29130a474458e86c323722e2c6bd8c11131635a42df9695122a5e4c9e992e3218e2c2c5e79968a5ab4b54b9d59178eda24fc4c699172672225cc299597097a5f3c7fe51d1930a1b0c370856d23a15dd6a288d012ee9556e4bf807b353a26148ad955b2ac56c9ea1f962332ba34a2ce1da9d130a670cd9386510c9e59a4a769a3d2b22262ac4cc9853132245491499b70ae6182c8e75b27b64e6a744c286c3353a46044bf8987131a570ccf191ed24bf6a744c286db22b601ecd3d925eb3876a74ce1918112fd670ed4e99c3131a678c4c39b27048647148da9805131547168e294ed364e40b44c684972d7e0b2ca6d51c5b53a2614d9399c30d862634cf1898704864c2c8e2915b2b1a60144c383551316108cdaa59c3b53a261436199c3205a6c9cba887d7353a261436196b7131a6c9c81699e3130e0e5c21d948706aa5564bb284b3095644f4a76989d2d7e0b3c16699bb2a8e5944d128f38a27b6a744c29559130e5b143619701072e125c21d824306aa4c2c8ad958d2bce262c4a9913d2e7e200cab79b992e1e56ecb8396512a964cacc525765b64e5d444c689872d8a6a744c286c3072e125ca43902d2eca654cbe89a63363e262c9c2973f223a0b2c1669aed122a55bc99793871f0a4f4cb789b98ad6f471432786512d6e5d22ce1c97f0dc215b48e858a5b14a3cf2d93da9d130a1b0cd93894133864d64cf498b326b6492c4c594ed2f19670ed4e8985130e1b0c816918112fe2634b6299c3353a261481686c3364e26348c0897f209e4cd4bd39597340a5f3c3b78f7d00f61264b3d937eb387262c23f838d3386261c2119b29131a0e3410799e306aa5e340b7932b1fde4384a769273033249e2b3dc2cb36d96c9e6588c9d353a30444c299352e022e6c5c58fbd364e6744c4f9767130e63cca998be70d8646e41aa902d1af659ec4c58d6b208a3bc4b3d898b130e108cd948383041e6a744c297010d860d54816918112fe2634d1e96c5092e11fcbbe99e329da05bc99599c323da49e47f7928b21c2456c8ee4ef1a6b246049ad94a112fe2c74b6794bd322a43dca28898d347a125c5e794ed37aa3bc4c3e91ed35162c2c8ad971b2f9a6b9496d92df256e40fc8d3952f2f265964694833d066a59b4c2f51dd87964772b3ddadb131a6a748c0897f33c6261c49f876d2cf65ea2abec9850d864c2cabe924b0ae248a487398d31db6184c848502d931a40b4d4e89853306261c4c483550d86407449c9805307639944c5924b041e11fc919992d0ca2542cd7a96692d9e65bcaa0501db53a46044bf8989131a678ccc1898706aa570c80e902d35b540764c5992d347268f47e6816f26564074a885805930a413cc02502db53a26144c386c3205a26241aa9983048626344bf99e32d8a64ac211954d24b664b4daa942d1152) (ReplayFast.packedGroup 6 0x473caac9585316e4bd4d1b9a5d218d4bd697a8bcf228160eec1d925f239d4d9e9b392f4b73f6a744c297a9373e392cc449181307625fc8e782b9056e497adcfdb9f365254741599888aa3b1264d4e89852f52261cc028e4b0d8662243f1951d12fe53c4c228423071a090caae8e6524966a744c297a9308a25fcc4487e32aba399449c8e4b00de03a4d5c86512cd23d2caac9a85239e464c8ad850f240245bc7eb4f4bb53a2614c9a97a91cca392c4bf806f35721944b348f4aa497492c328966926226d649bc91771f9a5b9c72a845708ee11ec90399a503d64732988d8890fc66a74725884f262247fc7eb81192f15492ed4e89850d8662243f1951d12fe5ea4c028e651c96261c985924b36b24de48bb8fcd1caa558ad5cc9850d864c2cd5c8e429e9746044bf89851cca3d2c0378e43239e6d5caf798112b2d6ca64c39b9f0846392cd4e955d2f5262244c49b2923026014bbd897eb73f6a74bd4980513155ea64c69a9d2f525c044c157a9b53a2614c9a8b9b2f52460458e9b9f36ea34a46bd89871c964664c4498f3193a3044b8097dd21ee627cbb995332afa262c6b5904522c66a24b4d8ea32e364a7496f92b7207e469ca9797932cb26ef4c3882a519d53a8ed4e8985326a2e6c64e97a92302304458e970121ee6a248b1957d131641146b5898731e66e7cdba97dd313e54ccbb98d291af6392c8cc898919da3a8ad44d5133511458eabe898b2846392abbdc9871316108c1218385092e0d5415689ed2ef6458cbbe957526566a9c1f19b8f2b9d55f6d4e89852afa3f3ca118e4aaafb55f432786512cd26262bd4c2b33111392ed4e9181131a392c7e797a91ad66a744c2993517366224a898cb1193a30445c58fbd23726bec74e8b1d322a6204c4f976725ae5144bef898731e654ccb8d9bb71a524a748ca82a52eea5964680995b1dde6d4cb80898316162f9c4bf94bd208a6d7481f91a71dbe4bfc5e796dcb00f35ec8229806a32b6edc7258fcf2f5235acd4e8985326a2e6cc449513196232746088b8b1f7a46e4d7d8e9d163a6454c40989f2ece4b5ca2897df130e63cca9991952da60a946758e0933d262247259a9d130a645c17a89ef05725804b0e9bb72da625fc3f195771f9e5ea4b8089830eda5ddca518e6531d2143cdac8e7332b242849bc81eb01d60e344c384231e0e6344217911107be45dc0938feeaeef62247259a9d130a64d45cd9513196232746088b8b1f7a46e4d7d8e9d163a6454c40989f2ece4b5ca2897df054a33ac7049bbd232a5ddcddb897f1f9e5ea46b5898731e654ccb8d8d29253a2c2cb808be7130652f46bd90452f264b7cdae903f234e3b7ca1f962325ee2f3cdbf59e9b3d24ed2c8bda9d130a6edc725919512fe3f3cbd48d6b326a2e6ca898cb1193a30445c58fbd23726bec74e8b1d322a6204c4f976725ae5144bef898731e654ccb8d8d29253a2c2cb808be7130652f49f59659322e6a744c2876d376e392c9a096d3232a3f3cbd48d6b326a2e6cc449513196232746088b8b1f7a46e4d7d8e9d163a6454c40989f2ece4b5ca2897df130e63cca99971b1a524a745859701130625fca5e82c10ffe0b0c3fe88012ade12647df9889055a0abcd4e89852e02260c361898708460e34bc196c536524cac79c92711e8a39242059b5921fe481c73b97eeb22f33ac70492f5179e6dfaddbc2b331115ea6d4e970113061db449f97a931113f3e4c59889353a24fc3b6970113065ea615c82b72f51392e4c68989054a62228f6da9d29da47b4995516393160e344c384233652458c7258fceaeef59641598d28a68321dc3eb8856b1136a74c44970113053efe5cd9b9f17163efcc4f8c9d2ee632c4a289341237235ac4c593eb2cb25ddc5e79bb6b1132634d4e8985326a62248c0897f322e24e4cf4876d26b2528444d91cf22b626143619a052f9e142cbfa85f300f61264d525889931a6224d4e8985230225fccae954f044e261cda1842304866da41c68499322e24e481698051cca53c49be8f6b096612ac8759b6d239e6e5423b95ef332607549bc96eab2bb6224d4e8985326a46044bf898732ba6d0c58e9b75297a645cce198f3173632c46948d0123022c74db78ceb193a261c6088b8b23725c04c029421322a45345f38d6b313e2c2ca89934337d65dd4cad90712cb24b6c5e78eef2dba6d4c97f92b9207e5b04d915b43b53a645cc02898ab08b1b0c7329844b1136a744c29181205a261cc8b898d12fe6224da19b150d86601473294f1308a4bec25984ab1f26261c211898d08ee66ea7c9c49936d94beed4e8985322e2634732918112fe6224d8a838d26f94bd668496231dde6d4c97a92fb25fe4ae47c9903eb3776a744c28e65130e090c3eb918112fe5b4cabb9b5926f266ec8bb807b2a8e09ec13e90a0a9e353c49745889b53a2614c9a8b9b230240b4585988912fe1f5c3b68877350a645cc7494a30a0a143c658898d362a0e344c38423232a2c74dba9b6f297a670c67598f3193a30445c5951323721b0cb8098051cca508496b934335126f1c5f38d6b313e6facbb9918d31fe4b6c24c995d1a525b4cc1f9853179e5964af79b5910c63d1cc089bdf26f256ac97b910f2c46420c777959f36ba40fc8d38edf25fe604cd8f960d2f6a61149969b6d096612ac23b98032c516116be7984526555ed601894f12f69)) (q (ReplayFast.packedGroup 4 0x54aebd4885f353a261436187590dc654ac94d9589377e15c42b98f138d563c4cb7f92790c12628aa5fc07b072e125c15294bf1d265e3c20a841708166f549948f2926563f9485a9b871ec154ae8ad9a9d130a1b6c03d90dd092e1b847eb952b02e2025caad5aefb5de5ccca11898aae676bbc21d83972e656a4648989850ec66a44cdb860b3032698444a8e5aae67125cd4e89850dc2456cbd4973306e601ecd3d9977044a68947eb803f288a69f44c487d712a65e92d77c397092e6a744c286e10db6456cbd4875900f64374d7799611312678cde899f5349e262cbc7847f368e3a4c20a8417081612cc2049329351a569479c99cf216a50a4ba9817924e567d643b857333ea204c8de5aef872e6a744c297a9056612f4d77898932a66082b58d6b1300d60863eb98213442425abd4c98d353a5ea4b808982af535ea47259a9d130a622415c82b7230225fcc1d9889373e0a946758c9d353a26144c398f3182264d45cd8b8b1f7a46e4d7d8e9d05665f74c4f95331a02392c8cc8989230225fca5e8b1d1f8a41c4bd498051ad65c04c479871377a4b6c6949659056e1b0c8f6837313162f9c58589ef0572090ca7884231e726da4aac8e4b353a2614c9a918112fe0dcca5e8be7163a32745cd8c1122b6558c7398119007e5fb4c5b9366aab3) (q (ReplayFast.packedGroup 3 0x6a74bd48941130a55a42b991aeaad32614ab495ef113665f28adda9d130a1b6c8ad9aef00f64374c9a975134f63f5ac9adaef353a2614c9a893f17361b6cd5e8c110dc22c74dba99d1313e3edcbd487591a0235ec8ad9a2121ee6a4448d86c3131635ac9e89045297e262467590c737d663d49f592db25be5a6425e8d292cb2544cbc95699a2b66a744c286e135de0e5c49f97a912361d64b4c9a9113161b6c36194bf13123afca958099339e3d0403d84972362217c36187590dc64a6cac49bbf0ae23c4a8d8d1b11c4e5554076947f1e0e101c217843931a2539c73895f5241e3f94a7696fb217649e2bc9d7932d61) (ReplayFast.packedGroup 2 0x26044c6897d353a5ea4b808982af535ea48159a9d22b646044bf515bb53a26148ad91cf0ae615c4bd487630932693c4c5987f10be6f5c98594ed0c9e28a4bae978f35c23d94b26870f318a21f4bac930d208e5bfa985da9d22b64c2ac3fc98b353a12648ad898930fe53b49855047a08e20d48d4515ba2b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040800080080000000a4001000000000000080008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040800080080000000a4001000000000000080008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040800080080000000a4001000000000000080008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 103, 156, 170, 173, 175, 207, 219, 235, 242, 250] 0x4040800080080000000a4001000000000000080008000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
