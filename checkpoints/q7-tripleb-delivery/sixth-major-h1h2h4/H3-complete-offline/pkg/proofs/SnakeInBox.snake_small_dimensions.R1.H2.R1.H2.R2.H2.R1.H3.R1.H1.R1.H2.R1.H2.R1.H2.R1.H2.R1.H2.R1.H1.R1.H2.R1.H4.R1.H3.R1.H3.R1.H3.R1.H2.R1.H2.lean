import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2d45689d)) (.fork (leaf 0xa213c26811) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2444788b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b452825)))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1742a81d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0xea1942a835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcad8e240)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1aa1742a845) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x5b036)) (.fork (leaf 0x16e2644b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10616d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ca19431825) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3345686d)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xd9dac248)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x202304588a1)) (.fork (leaf 0x101153) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16625449883) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xf61bc35863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0x10218428821) (leaf 0x131832))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0x1b21e42c855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc357f2fc)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219c23827) (leaf 0x110619268))) (.fork (.fork (leaf 0x102139) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629451883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19623c45883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xdf5b736c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 40 0 0 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1a21c42884f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21a432849) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c6b8d3)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe17c2781f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e89b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b839) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xced96242)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023c4688b1)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xdcdb224a)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xea1742a853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x16a2744c895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b632c4d85b)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb6d66234)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xd619431823) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4d81f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x104a07) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a2334658c5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xea1cc32835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc758723e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12789e)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0x1a214427849) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ba36c668cb)) (leaf 0x34c3985b0a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2781f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1d2394718a5)) (.fork (leaf 0xee1cc33837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x101147) (leaf 0x121892)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca33462845)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x72064)) (.fork (leaf 0x16e27c4b893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1bc35867) (leaf 0x125643274))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbdd742e6)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ca1d436865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844f89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x114a27)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdbdb024a)) (leaf 0x3703005c8b61682a04c038))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 12 4 (by decide))⟩,(low h 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c631461883)) (.fork (leaf 0xb215429845) (leaf 0x12a824))) (.fork (.fork (leaf 0x820c417829) (leaf 0x110a1f)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f637c6d89b)) (.fork (leaf 0xe21b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb4d62234)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xce19431843) (leaf 0x105e04406))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23a472869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d236464889)) (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xca15424845) (leaf 0x11f80e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1662ac51883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2444688b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2dc5789f)) (.fork (leaf 0xb615429843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c4c859)) (.fork (leaf 0x104169) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0x10c15f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744d81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd0d9a244)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x1b21842c855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x108a0f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11e80c)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744c821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12681c)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1aa1742c855) (leaf 0x12b826))) (.fork (.fork (leaf 0x820c416829) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744a815) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd7da8248)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a23346584d)) (.fork (leaf 0xc21742a81d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x720d412815) (leaf 0xba1540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x202384688a1)) (.fork (leaf 0xf21d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102145) (leaf 0x120810)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219c32849) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144858))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa2f45689d)) (.fork (leaf 0xc214427849) (leaf 0x128820))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba354668c5)) (leaf 0x16e2bc538a3)))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742681d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ea1d432835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xcbd9031e)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354668c5)) (.fork (leaf 0x1aa1d42a845) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x107131) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbcd722e2)) (leaf 0x17e2c45782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba35469855)) (.fork (leaf 0x1ca1a432825) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c4e891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1101ef)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12589a)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19631461883)) (.fork (leaf 0x108153) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61ac3182b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a804)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xd619c32863) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e23a472869)) (.fork (leaf 0xf61cc3583b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123816)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b234464889)) (.fork (leaf 0x1b617c2e85b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d893) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc4581300)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b235c698c7)) (.fork (leaf 0xce18c23827) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c629451883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1962ac45883) (leaf 0x143856))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdfdb836e)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 40 0 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xc214426849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f23646b899)) (.fork (leaf 0x1d21a432829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea39452865)) (.fork (leaf 0x1021e43a839) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0x122814)) (leaf 0x1ea2f45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1101c7)) (.fork (leaf 0xc21642a849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc0d7a2f2)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b324a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x19a324628c3)) (.fork (leaf 0x1aa15429845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1b635c69893)) (.fork (leaf 0xe61ac33863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba15426845)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x124818)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da344668cb)) (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d88b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be35c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc7d8830e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21a433865) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17e2dc578a7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2744888d) (leaf 0x146685286))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1a21842884f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14224447889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ba36c6a8d3)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xbe16c2781f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcdd94242)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ca1b432825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844f899) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdc5b124a)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c631c61883)) (.fork (leaf 0x1aa1642a853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2744a893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b634c6589b)) (.fork (leaf 0xfa1b435865) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb5d64234)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e6354698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239454869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b6334658c3)) (.fork (leaf 0x1b617c2d81b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc658523e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee3646b897)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c62cc51883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744688b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 42 [41, 44, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x340580a012223846010) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b23544c859)) (.fork (leaf 0xf61b43584b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1021842f821) (leaf 0x103e00260))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2744681d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c244)) (leaf 0x17e2e45b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0x1b21642a849) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021c436851) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc2d7e23c)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19623445883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdedb624c)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1aa1642a845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x5602c)) (.fork (leaf 0x10f195) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1da1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c69853)) (.fork (leaf 0x1ca1d432863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xa213c2684b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3945686d)) (.fork (leaf 0x2022043c861) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xd8daa248)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346584d)) (.fork (leaf 0xba1542681d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d42a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x109145) (leaf 0xc9d8c240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1d21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2744680d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe3dc024e)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1a21442784d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21c434867) (leaf 0x115623444))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3746684d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10f1e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1aa1d42e855) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x6604c)) (.fork (leaf 0x16e27c4c897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xbc5712e0)) (leaf 0x1622bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c69853)) (.fork (leaf 0xda1a432845) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12581a)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x103153) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16626c49883) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61ac3184b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1318b2))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xde1ac1782b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e33a)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232462889)) (.fork (leaf 0x1b21642a819) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61d439863) (leaf 0x13c848))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc3d802fe)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee19c31847) (leaf 0x110619430))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16629451883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15626c45883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xdfdb824c)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 40 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1a214427811) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16224446889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a432849) (leaf 0x118629450))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0x1be17c2781f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xda19416825)) (.fork (leaf 0x17a2744d895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43a869) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcf597242)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x10d1c7)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ba36c6685d)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc05792f0)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea35462855)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdcdb2362)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xea15429845) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x85)) (.fork (leaf 0x1aa2744c895) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11b806)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021f43d875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd65a5348)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba344668cb)) (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1ea1d439865) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xc758730c)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee35c63897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da394568a5)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744888d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe25bd24e)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10e1bd)) (.fork (leaf 0xc214427811) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x11218f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1b235c6a8d3)) (leaf 0x34c398570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0x130830))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da39471865)) (.fork (leaf 0xfe1dc33837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcd593242)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca35462845)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xda19422825) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4778b1)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdbdb035e)) (leaf 0x1141b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 27 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19631c61883)) (.fork (leaf 0xea1642a853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe21b43584d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb5563234)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b635469893)) (.fork (leaf 0xce19431823) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x720dc1a833)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239464869)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd4da2246)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61cc31833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11f88e)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1c62ac51883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2444688b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe0dba24c)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xb615429813) (leaf 0x129822))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235464859)) (.fork (leaf 0xf61b435863) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb155b2b4)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466851)) (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xde19c17827)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0xf21642a849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1422644a889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021c436869) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11e88c)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3345688d)) (.fork (leaf 0x14227448821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12689c)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1642a845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x4f01e)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb956b236)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c69893)) (.fork (leaf 0x1c61ac33863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3946686d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd85a9248)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c6284d)) (.fork (leaf 0xc21742681d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x105145) (leaf 0x120890)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xd219c32829) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1722dc5a8b3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe35bf37c)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe214427849) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e27c4780f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3946a8c5)) (leaf 0x16e2bc53827)))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xc217c2d84f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21dc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x121812)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa33462845)) (.fork (leaf 0x1aa15422815) (leaf 0x12c828))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbd5732e4)) (leaf 0x15e2ac5382f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1b432845) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20238440861)) (.fork (leaf 0x1822844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1131ef)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdb5af24a)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a631461883)) (.fork (leaf 0xba1642a853) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be36c6585b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb4561234)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe619c32863) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1622b41882d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4728c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x123896)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d234464889)) (.fork (leaf 0x1b61742d84b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x19222424809)) (.fork (leaf 0x13e2744d88b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39863) (leaf 0x12be50278))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc4d82302)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xee19c23827) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c629c51883) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144681286))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe05b924c)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe214426849) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x112a23)) (.fork (leaf 0x16228448889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b859)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x10aa13) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x13a26c4681d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x122894)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xc21642a819) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc157b2f4)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdd5b3364)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1aa1d42a853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x87)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb8569236)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b635c69853)) (.fork (leaf 0xd619c31843) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda19426845)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x124898)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a23346588d)) (.fork (leaf 0xba16c2681d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ea1d439835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc8589310)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21a433865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1622bc568ab)) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe214427811) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0xe21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1be17c2d84f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x14227c1081f)) (.fork (leaf 0x1422744d895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ca38c52865)) (.fork (leaf 0x106a0b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xce595242)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae31c61847)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x760d419813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x126645274))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba35462855)) (.fork (leaf 0x1ca19422825) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844f899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c4748d1)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a632c61883)) (.fork (leaf 0xba15429845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820c417811) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb6565234)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e635469893)) (.fork (leaf 0xd619431843) (leaf 0x107607262))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1722d41c835)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x102a03) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b63346588b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b85f)) (.fork (leaf 0xea1cc32855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc6d8623e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f636c5d89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2744688b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12781e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13625449883) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61b43582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb255d2b8)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466851)) (.fork (leaf 0x1021842c851) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x620bc1682b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd1d9c336)) (leaf 0x1722dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232462889)) (.fork (leaf 0xf21642a819) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644a889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c434851) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc357f23c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xee1a433847) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13623c45883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1aa1d42c855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x5702e)) (.fork (leaf 0x13e2644b893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba56d236)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xca18c22825) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x20220438841) (leaf 0x141852))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd95ab248)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xca58d240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21a433849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x17e2ec5b8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x148689510))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe3dc037e)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13e4132439d947e06742a682c887130eb41c4439b947a17dc3ac873e847b23d411e88fa873328443d3439793f627721cac24706010e4e10a8a3e8723286c4f989bf14590e3e51c80a30616042a1c6c96712d6295a1c5c90507150df61be88dd071724241344389875209821c3c145028e09921beca4711b2092c46e437987f6100413243759dc23bc2179c2f31a810dce1798d3e86db0bcc69e436185e634ea1adc2f31a710a4e1498c5286af0a4c62843558526313a1a9c29318990d461498c4a85370a6c622434f8536310a1a6c29b18810d2e14d8c3e86930a6c61e42a5854a309a1a2c2a518490d0e1528c22867f0a94610433d854a307a199c00b182d0cc615b8bbe86530adc5de4327856e2eea190c2b717710c760c38b9c85630ac45c6431985622e2a159c2b316fd0b161598b7c853f2dbc162829f16c10c561628b5c862728dc4284311946e1c2a183ca370c11068e51a81a2816728d4059406d946a01b2028ca3100a10bf63aa86fb0e790bde09e8a3a85e734d40008d36859b1ecc3da87b70f7209a4165c899113a295a164c211147d0b0e51d8139008e04fa15aca4307aa01dc1ee42af947a1cf456b873a855b2e545cb80a78c72029c52342a5983609c460e429b987230ec0cfc707033e28fa14ccc29152a30aa0ebcc5518ae072e0e581d7147a1c8c51f4293988e09d46244125980e30145ec8a8d17b504565f7811517e1002e0058c0117de2fc4148800b054e0adc6008125175e2efc5e8800b056e061c600812518062f9c5f48bd917b62f345de82c917590a465e18a8b178904965f88bef174a2a045d3400b8596049415b8bc1054e2ecc15a8ba305622e4c14c829305360a94156829100163bbc7768b228017002c598429185222cfa156c2ad16910a961528b5685370a6c5b3429385262dda14cc2af1709049615b82a7030e0ac41598bd517ae2f0c5e28bbf175e2ec45d28ba7173e2e345bf8125053e0a645af8b6116b62d3c0c48b4c824b2dbc5b48b6b024a0b0a165c2b7054e061c5f58bed17b22f6c1638bd1177e2ec4164cb9d172a29ec5cb42c797b62f645e18a8717890b161628b4b04d62d32162c299169d0b0e3578a3a856f2ed41398bb6854f061c15a8ba0830f0adc16182a7053e0a645b88b7316d62d7c5b08b5b169e061c5a642c385662e0215bc2b1171d0ad615a82b3055e2e0a15ac2b117210ace5bc800316f50ac65c3826d17110abe14982a716e90a4e14d829316c90a6e152829b16a90a9615682a5168d0ab615682af1dda3bac59042af80162cba156c29116790a9e149829f16c50a4e14d829316a50a6e152829b16890a9615282a71dd63ba458f42a780162cb2152c29116750a7e149829916a10a4e14d829316850a6e14d829f1dd23b9c58e429f80162caa14dc29116710a661498b4105320a6c7728ee316310a6e0058b2685330a4459a429385260a647738ee516350a660058b2885272cdc148ca351665002e5188b248013002456a800a851f0024569800a84ff0024568800a84fb0024567800a84ef0024563800a800f0024559800a800b0014533800684eb0014532800684e7001453180068007001453080068003000452f800284e3000452e800284db000452d800284d7000452c800284d328dc5198a5284cb28d45188a5084c728cc51b8a4e84c328c451a8a4c84bf2734005425790ca001a125c861000d090642f8006847b216c003423990b2001a10bc8310005083e4178002841b20b4001420b9052000a0fac827000507c638c800683df1c5c00341ed8e26001a0f5c6ed0005079e375800283cb1ba400141e18dce000a0efc6e5000506fe37080028373198c00341b78cbe001a0dac65d000d06ce32d80068363196400341af8cae001a0d6c623000506ae31080028353186c00341a78c32001a0d0c617000d064630a8006831f184c003418d8c1e001a0c5c5e3000506262ed8002830f17640014183800e175c0024173800e17540024171800e174c002416d800e1744002416b800e173c0024169800e173400241378006172c00041358006172400041338006171c00041318006170c000412f80061704000412d801216fc005412b8b2e0022094c5910011049e2508008823f127c004411d873a001208cc39b0009045e1cc8004820b0e5c0024101872a001207fc393000903ee1c8800481f30e3c00240f7871a001207ac38b000903ce1aa800081df0d4c00040eb869a0002073c34b0001037e1a4800081b706e400240cb836e0012064c1b50009031e0d98004818b06c400240c3835e0012060c1ad000902fe0d58004817b06a400240bb834e001205cc0cb000902c606480048157031c0024095818a0012049c0c3000902460608004811f02fc002408d817a0012045c0bb0009022605c8004810f023c000408581160002040c089000101fe042800080fb0204002407b80fe001203cc07d000901de03d800480eb01e4002407380ee0012038c0750009015e0398004808f01c4002403180620002017c02f000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x16f42e682b317c22f1c190857f055a0c64162859f062a2d645368b5a8b9f0c9c5f785bd14722f6c5ef85cd05650a465ec8bdf05220aca2e6cbc301ae2f122e5cdf9083637ea0fcc1f9147917261d783b304c1171e4998b0912710fce2938a25158a0fca2e2cc8b0eba3232258c4b104c10fae03e807107d504fe09f8a3a8b8701ec13245c1958a149a2cfc59f16d90c9e1938bf8806f00dc75b45bf806e3ad22dec32717f50ab61568b988aff15fc5d445bb9112290a145c287152e0a2a2dcc17f01b60a22201cda9080636aa2dbccdb0f7633722dacdf9121637ea2d9ccdb0f7a33722d8c951007624d443782628b5b0ed41d889348b4f1d8c11f8269000a09922d1cd1b054a34622aacce919b6337455843f3876a24ca1ecc55514890ce652183dd14d60f62199c2a51022204c51f8a3b0aae019c16443298332204451f431d86d6160426942c79472043c535810a856f27844528a46854f193c1cc42a58672207451d429b8c9e1ad214cc45d1216291a149c3f31489061e13585e6822b13dc1fa41139156229c13140f19b52104c6d5400b8532168c149829b056230dc1528329063a002c0c382a7056e305c6028c1917860b1c0898bc51786301c6028b95172e03c43478a3882272e745d88115178a2f0c6038c05174a2e9c08986ad147504565df8bad177a2f4c5f3811517f90c7618e8bcd066604945f14329866604941948be717fe002c60c45a383ae318214ccc7518e6168c631829918c9168e1588c33069e0d5c1a2c1d718bd0ac61a285a3064e2ffc158832917d1168e60a832717f22fbc5f88c13180e2a3c602432785622f945f182c705670a7c5e442b1853e0c745e7429f864e168c2d382b10566167c14f45a7855a2e6a2d1c57f1755167e52285a30b3e28ec5b5860716d1168e51f8b6b00d62da22cfcb6900d22daa2cdcd27000e34a22cccd63000a35922cbcd71076a35ca2cace2b12de38a22b9ce890a663a2a01bc0371d6615cc7584037806e292a198ced1051e3b4a004ced900123b6a194c31d17a60cc42bf82a7175d0c761948595055a0c722cac57f17590ab65ca82ad147202945cb4593948a355c1c28d548b2312941cf42198326087c10c458b947e088c02d839285bb336c16e8cdc8aff2e943298ba6842b301460386db0db209a2108ca4b13b624d44378420817b28fc10880bd042915de5218951148617e443688868adb17cc39f45678c621e6a281ce6d0a0639ba2b2ca4b13b62c3c4f145638e7228f22afca4307ba0ad426d84d30232031c132455d8d4e28e22adca7d0511152615d817b0515150e1c38265008a04422a0c57d057e0a1a29fc531095e134a29ec4f909f6099229cc0d901ba098229aca4507e60fdc5398975147514ae44b88a104d114965238845128e22a44fa8518876b0ed4522451991b2291a28bc2bd04c9143605181068a17246c48e826889cb24ec577893c89c70a1453b828889c305f41fa44df876a149a262c4fb02fa1362034c069148912ce0a18269000a0e1a250c6dd0dbe295a247c62d0d4511463b5876f14ad10c651f8a4508da154c21b83ed042203dc05e8264879f23041e7402b80561694525407790da098a015c027005601dc01683ca807722fc01d41f5948607d401dc86d126900e633888c1126900de7588eb3086200d64fe8a46805700dc01c803b006a00ac016826b0b5216ac4b785a5148628e451e89c112a222cc508893d148a21b421089db0966152c293441b9232244c134403b807600e4521803512ea28e4125c95108a100ee20d8039148600d451c803700e601dc01d8003005a009c014826b1476121c51f8a45092612344598951144624e449e867110da098c2228497070a123c50888ff0c8e092c13443f187e2291224fcc91194d0b0666d82c119b9127641c88de8283050451d420f91c2291a0faca4303ea083c443449b91fe2b9c47e4497947a1d5438e86f10e7510f638287a68497092c21e448f916629145088077005a009c47a83850889122e51f821b15360e4a243ca3b066a050a242ce9d04fa3a7a20cc7f3065a106223dc143147504f651d8a7f027911ce6e68de088e338d413b8e3688d33af4234446f94760cd409e446d948a154c1f8427f84fe3b1a234c27f1d8911462d485ab0cd622cc49c44398872291a0f7ca3d0e7207bc39b4445948a152c1f944438cca189221fca450aa60fca21ec257110910ee33b8a21127110e62278ab908a110de51f8553072510d63ab875b14ad10ce73684fd1cdd10c675885831d6509fe760827f1d8510ae2158a3a885f1e2c3c48262883f22ec20f442d91660e64508823d0f5a07b4134442b8d6a2ba435b44218f0e1e1413140b58ce21a8a00cc0190169107e45c82628437086c51f441b883e194c03b802d004e106c4b783ca883f1694525441b9166284447a8a450a960e141f94419900e0e5220bca3d1486105437986fb04c609a44368835110d105651e873715ee1cd21fac4d7157213621f5c19d0a9a08721dbca390fe60eda1f3c9c107550df61be8a4687cb20ec44343e191821e1c3388624879f22fc13143cb948a0f2455d83f087930fd452243c78f06292a1e1c33506010f063c18398877f15b452543bd84fe11842cc43bb9072221a1dbca3912a219dc35140b38ca602ca1d5c4a50a4d0e861d383a104c10e7e26984db018e)) (q (ReplayFast.packedGroup 6 0x17c40c344a9895612a4130450d807a14321edc19909450f5e1eb8ab707b5160e41d86088963160c2b785bc814f029c51c44af895e12c2286ca39062e1432352c17d03fd07de51e853b030207dc54f81f88d47087c11182648d43028c225469d94860dac29d83d48d3700fc0ec85608907120c4ae8a468d272b6451c804b0722251c08380a3148d1a3e4bd897d04c50e461c8894d08fe291a1c8c95314850dbe1b7884714850a3e4a7828f10060e42346ca39021e29e4084467f8a5e0e9429343619c8a38841b0467b9bfa383a314cdd51bdd189e6ea8de88c4b36bc6e2431986323662311cd851b31166e6c28d9e8b2f166c2cb462199c233d22d7cce119f5169e1d08cca8b4732d4665459f996a33421a8c351194d075e0eb8c828b3331a4641459383ae31f21adcc6918f90d2e1a585a31b610d2e18c85991b350c662c9831906960d6c6a545938b26361a18cc58f063218a4686458f8ae6189c67b45738ab2189467145598742188c66643a18742188465b43a186a2167c654435186920d44649434983ae0d2463f41d7867a075c6354033801e00341358063074200ca24ac493092912163af823b0b4d0dee50b870c86eb28a442a4341944e202a037c34100dd09162ac824480ab156402a434f8b1e0dea170c5af05c10a7e14f834e858b0a7c5fa82c50ae6303219ec29f067a0dd45fb4037890a00da317c4850c5d16562ca862e8ce739ac73d46679cd239ea332ce6b1cf1198e7348e788cc3392c72e465f9c96396a32ece1906e5196e6fa8e0a8cb337dc70446579bea382232acdcd1bc519466d28dba8c97369c6de464386aa3642179cd0105e518fe68182f28c7b3364676463b99ae33b231cccd919dd18d66578cc08017002c64f4357801632721a7cbf506790a7e1a7829f17950d3e5e38be080133b2400443459d923b32148c291190d0c561488c8480170a440058c8885630c5463642918c6a0d141ab834f05220ac461a4635862a31c2318c31518dd0026765800884ff3afc13f40379d5e00da317cead006d16fe75485be890b3a1c24245959d0a12122bfce810afd0dce713837286db38941b644719c4611c42ca8e2e88e311c471d45a39b2e16662c98d8286ab35441aa43539a9e0d4a1a6cd4d0699165e6a4834a8b270d6c2cb85991a8e164c6ac45998b32359a2cbc5971ae90bce68a82f2867f344419f43219a1e0c822cdcd0b06310d6e314835b0b3634242d18d1c8b37166c695462999e6189e66f86259992188e6598621994a167e647835198f60d260eb8c66867b302c16241d78ae6075c1a88349185a302419e41d783ae31622b9cbf306eb2f1c5ee42ad96b60ab2198cb59055900261ba800906623b5a004c0091dbd0dd61ba857306623b522b9c0091db912162428e9b0ae63a42242c4851d4915fe2bf8e990ae63a3a2bfc4851d450dce1b985951c650dce2388e3e86db0db42ca8e3086db11c471e436186c21654716436188e238e21aac35506c2164c6b043618b3235ba1aac5971af90d4e1a983550b26357a1aac5991ad90d4e2cb8d7a869b0d341a985931ab90d4e2cc8d6a869b165c6bc434b86960d342c98d5a869b16646b4434b8b2e35da179c2f30696168c692434b8b3634ca19fc373067e168c691433f8b3634c2190c36d0642168c69043218b3634ba18cc3610632168c68f43198b3634b218ac31506aa0a44618834c862b075c62e42c5858a0d4c1a5833f185d0b160eb8c5a855b0c842bf82ad06320b1418a859e8bf717ec0258a388c3f3a4c1ec8e948967387c70e84b31c3a11fc70f44b3929a291a249c9751476124c52242b78c9e28ec32986470965065e2b885850b020ada0b7c27103a2065c0b7461d86120604144461b84da18a4312456d84e212ac0bb816e8ab728f43ac856c8a930aec0bd855b0a91138627d84e08c3309c40e7819902dd123e51c866f091d110e136844287c309b41f042fd85fa28f230bc30b0729185652589f712f627720a1ca3b00f2015c0a14613926a2bb449e411981fe046426b413d827a0502066c273019918463a98a3e8c1f1d4451f460d8e7e28f2225c44b148d182600088328bff0014435410b821628e22f9c6a3147117b63528a388bd3237c52341a3833e068a188c19f06210d6600083588bcf223c52145e5911a290a251c27102dd11262248a46889b1134523444f889e291a229c453148d09de13b84a2821f043c51c4107820e28e2084c109147104360868a3887ab0f54521456184d600ca1e9c3d3148506ee13a81ba84fb09f42b04213842628fa100c201147907ee0fd8a3c8107000c04141f783ee28f20fec1fd147907fe0ff8a3c8bc709c43774347800e0d1a1f7c3ef14890f761ee8a4287b70f6c52143d787ae290a2f0c73b1479177e39a8a3c8bbb1cf451e45db910a290a2ecc7371479175e4438a428bab222c52143f787ee29121f6c3ed1489174e4ef8a4a8ba3278c52545cf93b6292a2e6c9e5149516f64f08a4a8a0b2774525413b827628ea09cc139147513fe35d8a3a868709b431242b38d6e28ea026c4ff0a0a2952025c04d0096290c2ff8a3c85230d0c1488c0f1822301c60281250b7a0a446078125180a301c60886cb14762fc45fa8bdf05662f0c0768bc48b7b28e40a68a3b17de2fd45ef82b3064f2f0c3438bc4852316f41938bf117de0a441938bef0b9e) (q (ReplayFast.packedGroup 6 0xec49a886f085d1496051852490b3154c33f48578a9a13c242ac68b0d12098a229ca4706d2114a428c68f0a7a1362427c139150604ea426c65311e90f6e0e883da909728444f34453948e114c53c844c90930da4132484780ce11b2421c391126910c651f8431148a28fc02f855307e201f421b48418a62134a41ec05d0279029e4a58947147220dc52140a5814a029a41bca3d0a6e01240fc48358cfe290a24eca47128e1272419c1790505157e521836b0abd20c62a58a448b0725ec2c1482f80ce28ea416c17510570c5c14148298cee209e4a889348863019c218458390da160a412c84f09d1208e5218045104311f41ea481f8396149a40ec40f14a9202e18f8282900b213c27948038722251c22547ff80ce10fa3fec33b05910ede51c85f9076d1be633b86830df228e23fdc2f7011604e206bc0d70d0e28ea3fcca3b027e04f4056805d0a791c6e2f3819104ae09a2355ca4b0b1a22cc2de423f820e0244084423b9916323411d823f04c90f56521836b0a5e0f5232ec283018a0a1a318c149029629522c9c8150d5501ae0358a44863b14bc18e447f815602441404385870a2912232c125067a1d445f743518722124c232893c855b0ab463b8a390e362f6c2c98a3f093e1d941a842b1855a31e451f8a3d18ca1c4c1588c8119290d8623f865c86630cc423f836088e311fc2384597855a18c22b9c4b30b2d0d36259834c809f0ab4027857319f50d4e25983528c8712cc3214315855a0c523fbc2ad0561075e02782ad03ad0a4615682908633013c15684b30631169e156804f0b4d1566156804f0ab10d2e02782ad09660d2c6e247f5809e0ab42c9458f855a013c2c747f1809e0ab42b98cf48c6b0ab4027835086930ab40278348867b0ab4027833c824b0ab4027812487430ab402783a119a1187e00586348b2b187c2ca40378c3e00da317c61f0c5d15fe30f857e8cc30cc4330465f8662197a1b6c47f06d90dce23f8e1b06e51fbe1988e4686e30cc4724436f86de0dc452347dd8336128a3ecc32f0c2d1f5633e88c112651f4e132853d06d213520e9c1f900ea07fa0e7c1cf03a6098228cca4704c61f2c41c85188f9f2a9429347cd947a0c3c0e481f8821b0434534810a8f9722b44578262833315340cc82c882030404132421b84262a8c10d41f7947a012418b81f68c93252c32447c999b60b6c66e47c7870a23fa3e2ca470146160422447bd94961e0c50885ce8f73191c47c46cb980e1b2c60247b38b5216ac49c47a5900217623d1c04f055a0d2424f83510b8a31e23d0c94b0cea24d21ffc30f03920c021fec3fd07fe29523cfc94712691e7651c810914ee04323cdc5370382149a380c5810e011e3e024853b04051e3619683008ed7100c6ce8d7f1b111ba664587130ed628f2373c27f0b7e11a43c743578f522bec3d3400b855a0d5c3738c770dca1e3400546e7862a002a372c71318c50cc672084bb1c850ab661481851855013e02782ad0bf60cc2027ca3d009e0ab438d8a390bfa0cc2027ca430662013c15644b38dca291c374447f9c3e387423f84b30dce290a23fc47f14711e3e76780088f1b0ac414846b98d72291a304c0d3038e1d2a302c6810c0a18223bcc52b07951d962e28c648e8328f401e8531030207e202cc1c70e8100ae02c802b0ac11d8623c848114a91a9610f86a48ea70e4423a86128ea3301c0a68c048e9f019452240e381c6038449a474d8cfa1a0413146ef9486251c377474b80c61d0601e85608c9318dc28c45e5948617942f385fd0a6607e2221c64908851cfe51e89b90dfe10522ddc3630e7909062dd82410bad1cf61c183588e77095c11c88f888ff1cec4b2847f14851cee4b08a46885728ec327842a8e73032c13246df8dbe179a39bc40904c91cd651e87550df60bf456d860c8e6714a452a472b8eaa09a2394ca110c9e23d2391c4331ce91c060518700846b322c11a8c8c858b336c3df8cdc853f171463c835a824b0a7c09282c48e370cc402582ac8e3336246ce471799161da46464715947a06f40fd4073821601cc08347139916089c64641fb947a0994351804303f513b62768abb09e11c4651e86fb0ed21772322c9090c8a23ea387c7c104d11c3604e853c86ef291c1b78a3106ed1c2e645876319191c266678707996232e2380c18105051be60a38a3a8def336c3e08cdc8a1737e42858dfa8de3060426c41ed8f5a07b43d341b7841e06dc28c46ef86de0642376c24d049e09822f5c5eb147a14c22f5ca430bee27042f546eb99161d7c64646e99a860dc46a246e79c3a120c70f46e59a860dbc6a246e38c8e23ec0dc87ac8d7f13dc35f46e191fe06c447a46d38f661b4a36fcadb0bc905866038c0502c2059c13246dd8bc6098a36aca3b066a04e2369c7b914ad1b3e6f88e04831b06a40c686108d9b381470a46c9871623ea0c7c5d9031e1772363ce571cca39d2361c29904c91afe27a8a548d7b1edc13446af8e3a1c8413145f59972333a2efc76d0bbd17ae2dd8b050ba915763db86470f59069e51c8a430bea16ec35781a715be15720c3c5eb030d1aee38187b50f5d06462eb81910bcd1ae61c58269107e17a235bca430bf226e42eb46b58fe61aa2357c1a7032217b2356ca430a6e01241ea46ab8fda1aa638f87e883f728f40fd8a93040107160e282608d4f1c9c39282628c13) (ReplayFast.packedGroup 6 0x36321b6ce1706d919b6076866d14750c7e076868714750c6e18d8a3d063e201c51c468581da1a1451d473d9606216a350ca470b021a82355c5890d55181639086048d3703443a5419983a206621d6c3ad0d35160e1d7873c8a1322fc2c145039cda39bc28185088437086c51f405981ba01621ebc3d714851ba63748c8c8b33165c2cc43e18c5a19341f04897929619ac49c48918b5616f2447ca3b015a04fa09dca3b066a04ea446ca211051222e4fd85bc897328442de44b7896e12e413048898ef6141224cc9f5149501be0378498910f1a3c2e948858cee21de40887830d6921764228a428e7b12dc39e48519c2a0db241bc0650ac10c36186830314a920d64528a1111f5209e18582868fdf1ddc42547a594760184243478f81ca03a4130474f908a1ada0a0ca3b027e29c40a0472b86c2197a38ac40d07b62952303c3490c6a127c3898c768a7314e42da8a4680d701ac3038a3e8d9b28ec09f8a7308f50226044808d050d1b1e51c809d058d1a9670084718fde3844238467b874a080c2d64237991608dc64640ab9476019c2374095812a02e41434091812202ac14346798eb21caa2f2c8130fd1162e249874f12da11ba29ccdf908c637ea232c0230042301c602816102a228e43658a3a88231b341b643db9b520f6c6d5440d9b5636a42068a4487ff10342088a5487b7104452243318cf60cc21e7cdab080621dc52142e5905201de43780768277019c09d42e3947e075442e4201947a080453781fe829b053436c8a3884ef1eb457a87aa847f13ec0ca84ec844b28ec197813e843319c4315877510fd05960e181c704c104360868a3882bf1afc0af81650a79082e08b826483d30a0c049828883c733142db8119999e339206bca3d0bf21e92017c8b3005d029e2c080a30519021e51c8bdb08c900d62bf803186e21b1a017c02f03d609c451f854d03aa12ec29885ab0b4a17043e783b50062035c17782e5010e060451f854d03aa12ec29885c10f9e0ed42d582210926035c17788351476162c018802f03d6169401a80a71489021e0f18087147e075425d853105de28e417280310b5616940c081f3006a25b408c4087927a0e4404381e9003e060401a41e9947228fc13286a3008607a42454087872228e411f80870092080a0f4c0470211021e5238a39047e027c01e810d0162021c21c41e3843228fa08cc493014e2912043c0f3010e098206bc4bb147e00c401781e103d615340ea85310b5616942e087cf076a035c51f854d03aa14c42d585c10f9e0ed408c830f05c6078c51c848b106a28ec0338a44823328fc0ea83c3060228ec152832d054d035e06b84bb0062075418783ff07860a9419682a71475035e51c883514760cd42c58035044228fc51d833503aa124c52280a7947628fc03384370ff61a8a018c54d0a621f3c01883af148901fe33c8826805f098c1e7820d005e25b4394402f8d1e12ec51f81d5079e098c000820d0416029c51d8335005e07a408c848a805f1a3c25d8a3f0a9a075429885c10f9e16ac1e782630002083410580a7006228ec19a858b01ae28e41ff807f0926094c2d2802f043e00d413287fb1476019c522402f947e28ec19a854d03aa12ec3e7848b005e1bb2101c947148507ce0218223040500d625d868f004613e4508885107ea00d42de407f94720c3c1da8a3f127a0e44442853d00fe0fd426b8a47128e290c3c783670d4501fe0bb81f303d2041c245807f005e098206bca3f0a9a075425d85310b820f3c2d587cf076a088451f8a3b066a15340ea858b0d1e12ec1e78263000200c4106820b014e16ac2d2889706120f0c12980d703d204642454221927a2bac499411980ce291206bc531097621442c285bd142100c62a681d50a6216ac2e087cf076a00c417c888d147220d451d80e507b5029e51f854d03aa14c42d585c10f9e0ed406b81190a9a075429885a10b5616742e087cf076a0c3c053888d0442224451d88890785088601181d50a620c3c3528493076a291c110817712da223a110c09f0a6220dc0ff8115148608941108a5502be115c23c810d04ee25442f2840d1489029e0ea8531061e1a9438a830f0b560754444888701c614e40bb80a6910f075444581d5110d222e1e1888a8e2b1c545234119947220d451d811901ca03a417c83da823328ec51f854d03aa0cd42498531112e291403384370272066435185c9070202041f783c303c6046206bc531147e075449e893315d628e406b830f0d4a221438a8887148d0f6e1ed8260912f28fc51d833509261fec0338a448c9327ec32448358c26254441a48918c26251c41ac8351489223e51d838707860cd4237813f005e0204130488d8a720be41edc17707b5222e3098a3a91131d0437648878302029a442ca39061e0e4411f80491486251c5238a39013e04340a28a3b0e511c5638a801f0b21145e15d8516910728e4069838e81f713a407d84f0910319343c3839890ff22d4326834290fb077400683ad007e21a22c8c58106d21642026c149029601341c3487b8d0621e2399c52d0e6515566758555198a333a43cc8b312da171a2a0c2470a8121d624988b30b8d21ae07485608f3f22a43cf486984c214e42b04867858a1bdc13445098a122952432ca3912a217e42f64863819e0344130486180fa099242fc3711cad21762a982c890b7)))) (q (q (ReplayFast.packedGroup 6 0x2a4c26a404181d201020accc0502b2056a0dfc1bf04c5266613a860e932f00143684995842a0c624c8c33b0271070e1aa8e6481db2f6463281c3093e0014076498f98ca28f451f8c790e2625da4c4cd9d12f10e56197839489ef15ec27b84d4923b24741608ce48a7728f4024853a82c7058c0af498799fa0cfa043c08706b5082e03e820a930b32544a0497f8e16219a0e1cbd91472319451e849f0c0e1bac10a419b8386066a242c485191925e66d989448c8309d4368461b8c82186a4bbc35b093d25d612a825904c111ae249846b09c925ce4a3861292df37646f647d981a61f62289c5131cdd25961428a91050d258e24f8cba92c3127c2d148f99b5236ac1b8889b14ad189647c862492bf362c6ce495d9bda25666d989451bb110266d484091b55080651e8309037a08024abc94b000a219a3afcc8b191a08ec139875e923b32ec48e4955800a085248eccc503c6333c48e49539bda1a923aaccf906410a36046828c8e1b127c65d8cce8dcf15fc373458f878628ea0adc15b14a914562c785728a27144c28a82648dfb1e7451c80430e1a0432300c7550dfa17821d6c06101a20eb2019c03f0065061e300818686330c641a58625129b100c6bf489d8e2a1dd631186248ee71dcc3ba8262909f213c51d44a382f2128a2f1c7050bc51ee648487b88f031e0444e476398ee1d8c51f489d8c9a22723b1c7f50ec506ae0d582628ec7127c3b28606888718b4221475f8ebe1d8c13445898b1a16242e6494b99b60b6c66e494984e609a20cac195037524ee0c088f29207256c28c45ef8cea17bc2f945bf864a2952234c5bf08d12406335896d127523fe451896d112d23ce2c289f509a501b6034806c81db23fc479408781da021a303c8ff01da181a156c0ed11fe0ab23d1c8ff01da1e8a312c9010c49013e07688ff009d1956480865488e7240423941d781da075a18cc0ed11fe0c622d3c0ed11fe169a2acc0ed11fe15623fac0ed0fe9163e07688ff0b1d1fc607688ff0fe118d607688ff0c690d260768348824b03b4092449f91fe127a1d0c8ff01da0e8230fc8ff0c3d002e47f800b195e330a13fc90304fd11a64818468928b24046e4494391fe32b24a0c8ff195524fe4808dca8d7b1ed435e4041808200ca0bbc1770945248e0c0857109a50d2e47f890101da36541a546e7920618bc373491f85823312003c00714a924766738cb10b452316462891b93ea028c523491385a629522d7c5af0641222652589f7111114ee29d81f8922305e44674047808e01e424540b1816201ec1054905921624121e9ca430a760f4a485ca4b1152222a483c181119d241652588a90b7a1614141818092073ae450a8eba920336fc45b8dc08aab33542aa4847908e291216dc2db05ae099247fcca104a6328a26bc4db152e135a47ec5170515120e2418a42806b381401a43df90be39920e6c47d07bd07160e681c491f3188c310c6210ae523de33a895110de24da1eec36b07b90f7e02283de91e703b42e28a3d04761194303433d81da28ec5f88751069105be0bc816e864f03b419e808681db2f0c5e2832701da28ea478c6871b4100d642880348de314c437842d186f20b441fe46cb82fe0a1219ec33d024a1b2c5f848ef895e1f3a302c86f0c0923b62c085310302026c25784d891d709941b4839e91cf28e40a388e28c930c846728cf8872b0c241ca456d91ce173a259c649148d066e0cd856c864312cc1904573896615ca19fc4b3067d18fe259863e85e712cc179431989660c621a5c4b3069513462c0818109a22b2426948e994221ddc2e748e795fa1732472c5850b99238e51c80430d19212e459884a91c3129446fc5310a4d0e5e52588a9072d237651d80670da9026e0c083090dda026c14148db9496288446cc8b30b9d235e0bf84fb09b11c1e67485550b6e1c1a467c581050523162c289f705051d6e645876d191918464b6875a8c1f36a46d580f10e6d0f66308860f00d20f641f6475b8e9a098c437893a8c1b183456d85dc8eaf1d5c3ad838c91870014134459394421dec2c946c781221b1a460c09d022121ee15d82888deb0a24142831b014a17ca36ec0c709b504ce09881330e3a1bd438286dc857f288443d42b9857e0ae452a48bd815a1b323bfca4507ee29cc149477d8efa1dfc13148bb9b5214ac6d548b9948a155c03383ec916b28e40a286c6916328fc19681d5073912ce683831b1a090a462598291115a3202148c291193122b66458c8d18f22aa463b46dd8d1e1b7236bc1a104d11b4636886d704d107960d681e504c522ae2048a44914f2aac14048a1833e1c14171484388ea210a0c3c86f030d1a6e0e6869a913f2914033848d07d9227631683429133099428b80a1019b024404a80890199182e6328599147a325464b871318ee0d6a1bdc6690fd10c462da8e0080d7182c1bd831080d301ac0348a3a8d6f290c41d86b68c7b22a431e485b916625b4499480799b60b5c66e463d93ea198231cc63d0c72336c66e8cd3156233123c6c8e511ce24ca2f6c947115224fa0d9c5ed036617ca330ca4b0a0a2c042e6465f83aa1e3230cc1790c310dc66d48dab0806227c521436186c20dc21b9c37306e10d361b9865e86430c841a64315862a3262259c29119350dc61b8866086ab0dc472c435386a612cc1aa8d928e970d4c6c7468786a6) (q (ReplayFast.packedGroup 6 0x12ec51287df0ac9037e1518a3b00ce02b438f81cb01be0cec1ce40df8aa602b440f85a5144a2adc52588a50a660dbc3de80df1486256c2fc866f0bae085c35340df8b4a292c4528553015a28943de8783103e072c38f82a31476019c55b8a11148614cc51c80df0d0a1f5c3448a43128e28e451d80670e4a0dbc3538217041a1ee44ff86ef0bae1b7c1fc85fb036a15cc3bc40df866a20240cc83f90fe2037c43142d594961e0c25c42a3815a072c15184a510b10a8e2d28a4b148616a415f429d85460a7427142a1845a0992056c0ad156e154c25287ce815b16945128a4b114a02b425d87bc83a31a0c4b681d0815b290c0568a3912b61fcc2fc848f144a0b542d28a4b114a154c1508a3b00ce16a417286770f121fa446f81d5116228243a2856287d7124c246843a8543290c51288a50b5207620e8c0770bd902b65078a2505aa169452588a5015a1dec4fd85bd142102b62d28a4314760cec033855303a228ec2a98585015a1244244824713c61f3a0e8c1d1149622944a3819d14762894404846b0d1621b421786ab09da130c3e741d1909e037c05680af098e280a07aca4b0ef6222a056c55301ea28ec19d8067109e037c42380af015a07441f5826513d20a844f24a0f944a290c2d28a4b114a16a40ec4a0383a2149a4fec22914a92576238895d1c01229e453880a90c3070447040f5820a03d443049d7818e0a02430c19d09dd0b562d28a4b0aa61e0c50888db09760b540ea867e88df194c15286cc85ab16945068a3b00ce292c51088a50aa6290c4a3886105fe169452588a514221e0c46d8553141a28ec0338a03144216f42c289d709760cd423782fb0b421f3c4fe81490296132c16a873290c328e433b887703aa0bfc19a88090f6610dc05e87fb07f2218441742d585aa138a501ca43128e16945068a3b00ce292c5088783114a28842de858513ae236c25d855310121244244846b063e1a2403b81e103be07543e883350fb6167417d87cf141223842ee818f07321ebc29484cb0ca607c450184e305aa0ada506ca4b14221e0c4528a210b7a1a0c4b6864f106a231c3d94a0b940a0a0206fc0df07d9237e0e088de83b325b434185c683a307640e84a098a66149a36fc6df14851d260cf87490591281616c82d504c9280e51d863114aa0cac3664a019cfa15fa42bc19310ad1e760c9821c8e771ea43d58afe84b303d407f8292819b0274066425584aa09642e44119997204643aa429f8b32261414f8874836b05043ce865308821eb40f6873b071609a40da849c8fe328ec05e87f093ff251c03b846a93fb28ec1fc87f093f30e1447a43f981ea03fc1fc48bd9476051445e49ef81ea03fc1f749e9832613ec27646e78f061a3c37349e5857627924f3c0f501fe1dfa0e8c1d104c127960bf84e293c714b429484cb0572138a4f0ca3b028a223a4efcce5067d0b6e3df88c305b52776206887c93771a1c4dd49c9864e27224edc64f0f59276604a826493af292c510890a93ab28e45ed833c93a736dc32a49d18c4216dc1fe49cf87fa169c2db862085c328f429882e0939316644c242e1947a0c244e442df85c20b7a4e6c5a51152292a42ec85d0bad272e4c585d6939306040ff49c78dee27163e4848484e7183c13988ba8f9b28f429881810f99270e32788fa931329146ca8403131103b651d8bf101d9137629881810b0213724e0c68f0cc109fe43380031295002613f8008934320443b8863282b3056460349998b5e16da107c1b70e36083a1b6ce0106d90b16162821490971d2c6d047039c0a1a1c4dd8df08d77266445d46338e061ed435d41bf90de21b40df4187830e098a250c633134103b66628cb118ee31945ec832706b628e40768a3e82af301c2508c0481db03b42d181568a5714ac2ed47b19b2a29146c587811b3a35fc20189788dcf28844fa884a8d771ec457386ba83c7078c3aa41578c420b143e486e7180e301410a8157000a252a4dec12506b526ee6d089b79b6e25024dacde50c4d26c60cf8398930315d40518286927f35fc3c0462d8c5a0b9248eccb11972167c48e49139be638123c0c59b128a3654311457384ea0e1a1feccb10ab2188448f857285a30b4416783fc8cdf19bc3c0487d99b6337416e89128dcf319451e86210ae61bdc242c485191519ce1aa8e65086639d433986e681370054006809a826704dc3c281328c3312ac12686188c7f0044007887c86a718fc1a942f385e60d4a321c63f0c850d16179864284ff09fc1a24655927e19524a1c93f1bbd250649f8ddc862b0c544a142918522250a19fccff067d21d664b89408c03180451e45ef8bde28e2417ca45092625b441783f08b271a0c2c9463d8c7a292a404c48d10e91646011801f0b210c4e18d8808860f12ec4c0403381a200ca0ccc199147d07960348306838f0e14189408383160792020c1c70081010e02181470446016c04140359be200d241eca3b028e20f24cbcc07180a265c0b049af80ba055c17b49ad9c0a37946f8435986fe0d623f8c38705ed15ce3f885728a27144c73649ab902226a63b887e8934f33942d744119be61042190cde51bd9013e0278320934b19c433a8262934324242f4499f893e167a0fec1ff14d207f2158c2b11281182e3058940928b36d44a2499d8b6e33924cdcc0702ae3012320cc07180a19040b0415b89b6) (ReplayFast.packedGroup 6 0x1c9e19387628c0f160448e45fd8f46181c51e41b991ae2adc0c741b1837206c43d441978ae2065c5254315862a322c14887f718ca318c5538c8c848728fc51e875d0485107652588b30839014651c8a430bfa014202ec05d148916362c68a4a8ddf1bbc02746358c6a1c9a3acc0110eb11f0631a882a81e303c452245d18a9a2182101c3b1040512862508a468a0b292c2e88b130a0915ce249857285b71f0416d469b87661a6a361c6c31bf10a7e14f860a9383007c00d8234905b009401082348e7316144fb891b10590fde26c873903fd01c61fb807107d926a629787ce933b09d42e547638ec622822c6c58d0d56266658b85ce835707ac0d54991947201cc06642cd8b020d8c16644f389e62a74277476d8eda158a4bbc36902b5137625282650a7a0da426e46c39bf614e4361489f838228f239cc1d30e711a86523836b0d41058e04a854282bf29141d8889e82bb057c0b1815d0a79227e2a9889e92d328f437980d6923f28ec24680670ff5247605082848bab2b642ea491786c61352109c52b153e084a458c8b11495243e52588db11662c5c16a48c79496288445988b185aa2c5c3de45498d1e292a0e7c261039e019410e43dd948614bc1ee449f9d4e127a29ac247061215221e4ca45092614d453a83c8914f124c24688b30441228663b8a3f147a318c2e28976912f11ec17b86530926284445988f484371f5c14080c9017e086a449c2510aea1972445c90f122e295a162c9cf058a1882089c387009a044a431ca450a960e0c1f648578b6a37420d0c1a104c921361328367073d042651c8045028e0422415c7270ea920863e48234903f029405183b6903b099429e88568fe3213423d47df9c0611c21f8c067019501763bf83f100ba018c132837f04c11f5e05d80c30435101645488968573101415c47d1814a19723dcc09f02191ec62e38a428973172425c479b8aa60e943cd44b3948e22a425947798aa6237a3a4c5530e910b360c0853e836b06d444982cc8eb3073c41b474f99723354383422d8eba08b451f4749815a237c51e4745947a14c40c086a3038207f23a0c5a511211cde29e819584ca145c0ca457b8af6282a393c3270b2e32044c28cbb074226740274711947a1c7c39a46ef8ab22662373ca3b015e26420fec1fd14791b7604b86dc8dab28ec5f887510fe91b26252853d0de119ce2a683e687df29141f78ac307910a86207827c847725b44e142359916323411d8a3d0b8a28fc11a82a08bdb292c45987bc8bbb28ec033833510120bda2d7ca3d062e1d02195c8211485054e51d853d0d7e016c195815305ed13b65ed8a3914762fc43a883fc893f397c339404f864e165c640898506b6127c48e8cb10ab2013c48f85ae8827201c4cb439983da1b220dac6d3112a0b32060c68309d902b60608a25015a228c33d416f948626e442e40ad894a0e6406083b10d0622a410184930cee28e42a983b5074a05bc3c18a3b00ce1a2c3448685144a02b43738a11032e063c2d28565082606d405544138d061a1452189470dbe20e442a86d503c2194c3ed83c08733169452541b5828a0e1c209838107dd068629e8113870213ca060c4a50aa60304521852f0f9d03060da8a3b00ce16a406085a5149628942a9880907da0e144a388a9066a02b416a8a110b0a27d43dc818f073228e408987f30bf221940d087ce873328ec033855301a6032a0c7c17f09f61352060c4a5018214bc2a987ce8183169452181b51476019c0c7833b144a02b42a9819d073207543f187d11162282410e875d0cee28e43448685149622a416a87bd0b0a030446f80cb0bba077c4ff4399949622a44fa82d483e3292c4fa85ec831f16943458a4b115228943448783033206d451d86771472290c3428067015a154c50887bd032e237c0ea87e30fa21f6c17a8a090182032c4ff88a103be0e643d7818f0bba07c415b41ef830a06042f041b58b4a28320d0c5330a5e14c40f78563034209a441f81b488a325a422840cd93ca033236ec18110551b5e43e840505a519be29e838109dd17b6347850482271c9c39281130bd9032e51d82f701960e1a209c4130e6d19a60f782688bf7251c03b86128a23143c2888630815328ec1c3826501521b32060c0c109aa030c05d821c87271b7426940cb8bf6211a060c0cb0182087217ec2fd0e220e4a16bc17f05ae0a02316c3f10bf703dc1f645ed947218b41db4573870a0fb2295c2a50e910346068856089db204c4d444e588e6195a168c3fb08020b42205c51708160ae2263c1c10d46087225cc69b04c10b4e66d8cdd05ba252c169840b1039123e45181d888131c5c3ad826885a3281416840f192f21ec420480f112961882235c87d0c91080e1da83a504061392217c31b114d0fe63ac85e0873b231c46586de872f090436b437b9486256c3a78a42836b06d423642e58cd22f6a056c5a5015a0ed41d883a51486292c51088a9128e13943cf882909261a143c182d513f60b941da83b111520e9452189470c2628e450881970aa628ec03389ef012e0dec1da83b1074a290c4a38613066a28ea1bdc84f05ee02041c3830b0cb90b9630c85c882df28ec033833b02de213c05785c88547292c3bd8a21072d033628b80cd04c906d652181ef0a5505be124816e8333292c4fa89c081bf1fcc1bd40ad8b4a292c0568a1101be))) (q (ReplayFast.packedGroup 6 0x32fc31c86430e9e15546588cbb07aa28842c9888505590f562d28a4a8537002c65f863880d332fc6698706808301642cb82910016318c6328a45008233c41a289810c7232fc2ba81bd048e0c3c196830101b212dc3cd4059948a01040928bef00b216945258069148a16945258c630e7e04941938bdb17e20124632829b144221da14dca3f015a291c23e896d04960f52034c069062a31dc0928bef01a6318c19a85a90b561cfc1938bdb17e225b412588ff0cd21ab4523835f12ed01a6678834501a62604197861680b307246314041874e26c430589b1074e25940068cf105ea01640208a3f00d228ec341829a8c170d142cb82910016003431c8cbf0c160bd42ba49b1824a2fbc031863e933b0c54658800b197a18e24c0ccc5001618ec31c85b7196232f24b2c5970522002c0068c63053e32fc31c86430aaa0bd44508cba92ab12941a8489f815a227a2acc55913a125264a88677098118363068a3c890728e41638483021525162998968842728fc152819f04250fb61f68a448fe30bdc24987f0802b005400689750db924ee06d84e2927305f41c34937820a0fda188c6290621041608284d2923702b4523490f88c61122482c02300360c2c28b809d048e0a2a472ca3b01a60cbc45e48e39476034c41e48cf8c9e25b447a48c58a6207042e045e78a6614bc2f348c182fe145c05348b99ba218a4462473d8fc21cf2449c713147d222e05188ce8bab098c37985d48c4725146ca862290f7188440ac9c10eb6255a350ca4708fa1a823b4ca3f00ce155c3b4481390321c14153429b947625b414d44438f0e110a3c4c067086d037e3c4881501bd0e7e50884210b9d0de62d58008839b0dac29784a507260e7c1bc81cc85c728fc03382e281eb292c45280f490073654522864b0ca2253434347fd880e0ae23f3ca1113b51f960de83c282bf051446040f7948a057c1d8848d00ce03dc236469f8d3e22cc2d28a4a8d3f25b414f832717b21a6434f87b28aeb28fc63b85c50eb10efe3a789868513228c45b8a470aea2b341df403992a200e2062ca3d02f6031414447278e4e168a3eec99d0d850ab65f88a3b14721d4415640f381e6039c4014351870213e4279410d89260d44110810c8c97192c6ca8da087db019c2a983ec86b70c9c1ad42c9833a0b223dec5370a4d1da651f819d0ff91d6664089848e7f04941938bf10df719ac5ed46a981460a1c4c088e48adf16044f240ff90221aa2058c0b1070e03fc22444a78046009400f856f094d1496052852486af206432783568d4f334c674469d9336255a14dca3b10320a6a0bbc75b02ed19a623e8a47072222a449c41ff9442216a062c0c5019207fa003cdf91bf61164003888a8c3b29141c188b885930b2451f45e38bc628f22f8c64f12da08f2164c5570591089e1138769147904ee6fc84591bf502260448091027508060128021147a05ec35182008bcb29146ca860f0ca1130649b8b11126912f625e84c10505074e0c081d28af305fc43d453b947a060429d43bb92b60eea254c4650e2e255411a43b7845e29521cbc0b9089107d6521847d00921a720d9ca470af2117c22441a79486254451e85f90fda21941db81b30c560e5c43681f50482069c3f28668872f290c4a88a3d0bf21fb425486a70df61bcc2b18077072d178e2fc85d886b30d741ac450783d20fda280c1790fb9013602685010a0e18c22eac6af0bc5085e10b8612875714bc1d5458d804617522a8c023004a29141d283790702152c3bf41af8f5e06bc3d34535830a060420a4505876a149c2a58a4482df17c40b744ff947a17e439f44318862291217ac0dd007e1d6214bca3b0c9e25b4409868309fd05de38b8949046903ee3c185e48153172c00186c2807b1a2c2d28a4b01f6284430e87e10d0a1f6c3f381c90d0619dc45988db121e28ec51c82d509760c3c2c287630a621ea401181450d1a00f4522854b0a4e0bd417d83af01521b340bb8653136103ee07d8a448227154452540fb8cee1a0c51c85a514961f9c45980fb09761ef207dc5a514960c3c51d88b30d120bec2d0859d0d0a0cbc45e854b0c3a1f843f388930d1e22242c685050a6a161448d88990226259407d82970d99224e2a5876303421ea42c286aa8df3028c449461d8cee1a1451c830f0df2238a2a8c68f13ee1412270c4e10f5109e62c2856f05a9024e25285310fc21f9c0e482eb0b4a0bec5258677147215444f189cd05aa28442c289fb120a1874262809304f224ec0f9826493c716945258a47116612942a8853109c20bac34286770d0628ec4738a390b4a1f9c2e883b505aa16143d48023028a17541a880ab14891c0650a84b08aa319dc51c868b0d12169452582fb05d61f843f389e30d1e291c38088890b4a22cc52545478a8e154452a417784c212bc0bb49e3949622a40f8493b939a169452585ab0aca1d0425d8585162e24ec08286f093870da414cc299089126d650888f48ad7094c2b5497786161bb4180491d88e223164da8e028ad715ac2e7486181460a0c46285750b9920ae18f87e106011f6655287d8894f129c3d447b99266088449e831f072217523d4c2650a7a25da3d1c19f033a1e9a254ca3d0d4e1762251c4a909450cee19d806704391d8e29884e08bab28e41c387b904c9087e52185d50bcd07f618b870082fb28f40be821f03f9) (q (ReplayFast.packedGroup 6 0x28be32d8ded0e5618ec516c66310a216541ef8665801239d42bf846886ab0d543324a2b86aa399a42fc85f0cc928a642f8e6693f337cc703465b9be2196a31dcdf11c0d167e2cf863a8017002c31d461f8c3e18ea31cc59f0c71279600586389353187c31c45959d4e1652317cea70c5d11a67538468868702941a148c19442292a3fec01d118112a609284a885930b2451f476d8eda28f215cc7fd057116664d48a3e851322cc14444a3801e128a1d0c593074100ae1d9802a8957164c2cc42498956092217ac00d05e9278e4f18a448b270c9c2c944f193f213c220fc41f05a926163ae856292eb155c4f240a7862e06044ba80a683af075c4c24a2788e619624fcca1513f213ca07aca4b142203d250fc4930195177e51e85f70bbd28762d288c6943705a43ee472d998a16dc39644c78b2e269a02dc05b098d035e29785330a62035c521470191d61c040d04a1986de135236acbdb0da9240e48186208b371c5c3ad859a91ff23fc34346db980e1b6c602448b80b6122a50bccdd0f7e336a0b5c0250046183a0b4c16902d622ea462c173030622ea461c01b003a183a3b8c54d094a23122cdc8c304690f4e6bf893f0b361a1a0fac82d132d0126521804908fa0dac0fa8abd07a514ae3b886470f6e14aa3f8c6310fe1247e51e8c630e2e247a509c99f0581283e3118dd88f9b32043e644019366158a1ebc77b14950e8e52183a308020f5a2b3c6bd0acd28362db89de941737444db421f86de0dac10f45678ace09a2501c9790d0d27fe1da8948886329141d8843093cb27a40d049e390961a7a4edcdf908c237ea4ebcd89120112a64b184a90b250ede6fc8dfb0fba118422c83b693a3258c4cf49bb84ea183a0a9ca3b0a7a05540a9498988ca183a480c6691201100e20189ba8ef312b43bc413d85fe33c203cc39108ea24f202bc05700f204f20e2ca3d04c207142d748758a7a21d243bcc77147e1c1c3fa88768e1333143bb87088d3f26dc3b5869e85830b043244471996220aa188c31108e12556355823e90bb262449f456f8a962552217c8d711d50b9e3f6842e85771604051856f02fe0aec173417d947a14c40be410f94720b1c087848300962172233c3b50722119c49a49cd855a32c43a749c985fe02aa305cd890c150aa615482ab027107ce18b81810a6207040f949c38cd621e2388ca3d0fda1c42491cd8b0b3522e6298892286230c4445c49b189d62b2c27740db81b6275a4d4c5570fd5263e3ba89190d7526062cb896108ca12124b2caa50601084e3d6827704261eaa45dc8bb1486100c522460f8c1e29124a1c8ff0ca911de193857518c90f5e23b83d69283171448fc9bd12c11b2e15d86ca8e0f31dc383490382ee2582480c69f11ff36546ce48d19476123441e48af9b9e23446e841ff8d0607fa0e9ca3d0612074a450c5590ee90eee52180770776098a015c1dd0055224e4a88900910b12942a583a513510b9e173828090ef258c3b285928a571eb4295873a90eb129426b4327864e261443a88ad06b50f5e02283d68edb17dc3b644319476123451d8a45147e247c218482b933e19242fe880d85821d2a3f5ca3f00ce0cd405e47e98fee01642b68c6317de2f6418b87e48f9b261437281248f13258437285968a2f152c279440f81720a020b7c16f14850b8e51f833505c50ae615c840f0a2d102e4c3880285730ae42054773844e122a27fc80109fd1d561ad89608e9733144b044c78a9a131a39fc4d9156e1352396cccf13bd1c964818a46824b04944c28875115a26f2383c059190221d42ba8c6513791bbe51e8c630b8a2722356c59312c631942e2889318c501a630f806883af01640eb469f9b722502343cdb9128519566dc86548c971d2c32546698e96368a31ac6870c95182e3438da2867f339c19f45fd99ce1d522f6ccd319d50c5618a8cbc8bab0c5465f400b862a002a148c2911979168e1488cbe8b3f0a4400545998bfa167a2cbc5fd0b45164e2fe8cba864f0c9c2cc456d864e165a092c1250b3107361d281cc834f069c51c41d19442074206fc72501bd0e7e1cf8a4a8ad71dcc2ea42898512292a29bc9c3148d128e00984a28a0318d43774443944222121eac71f101a1fac3f443bf8f1228fa1ddc3bb148509261248500874f11dc334433384a620aa17ac3a705e90b962b68a4a856322bc221429f897615aa14dc2e517e103ee32388fa80d318e41df82f280b304942cb4041948a0164020829b00b201043fb8291001603ec2d2806881f732c465e86390c861d3c14f8125064e1cfc5f88bdb0d3e16945258a2101f60f545258a2101f60c2c158872d0a750a6e2d287f705222fbc092829f0536190c65f874f196228ec1998a4b144228ec5f78125053e1fdc1488cbf0536190c3a78cb10aaa32ec3418a3f131e1fb407d81cb094a2162199ca4b0b2628f402487cc855b33142db86a68183051404f811080d301645258a21055a28f43f687710ea201043fb8291148a0f540608bf1024a0a7c14d8cbf0c8615540348cbb198a22842fe832f033a07545ed82e3066619dc35a43d580b21c7c51f8a4503aa129442c42ad80b229142d2853703920e945258a210a96149c25d85ec80b301043fb829119e20d1414d8981053e04943ec8bee808329141d28c6500b2165c148800b00820ab45228c630f361292156ca3f0aea) (ReplayFast.packedGroup 6 0x37444eb8d89198a2fc451d8e0d1c9e05cc3c08dd91b2a13e43148de513f2196c17e41319afe36246ce84fc80bb22cc13686710f0e193440483430d960a1415e82b900b904be098812f0cea16c21fbca3d061206042c084d306d20fdc28380a108fe0bbc140808d0d990bae6588bd9054632e46628ccf05d5149e2e2882b19e2110a0a8c151135e0992283ca3d0302141a27ec4fd127d147e0b984f889fb25e44c4855882a328ec0a8888e89f332c45ec8a390eea0b144628275100e2652278c8a10c4d0bae2fe82eb07e908566c4821488ef290c2fc872108ed08566ca8d9d0429100621a840114ad0a16142828b063614d2253c78510250b16658877502d6230c307894b0589053663b814d147d10e64db869f02d6230c4a5864887eb31dc2788a3e86971964352872b07e908566588bd9147225e407888c50e4e085423289ba858b11941a5417399622f641ad8961058a28e20a6c77502d6230c462875f12960c646038c0508ca053435d4171947e32c45f88a3d198a31dc5ec8c6506b6129c51d82a31972333c51c89a702e21bdc36d843882e328fc6588c65147a31dc5ec835b02e60a8c65c8ccf134e1f240b844a792c21d940b942eb99622f641518cb9198a333c63b8a3f05d628e219fccb117b20a8c65c8ccf0ada0a443a78a3913be0cfc253872689e7277c406833e8883110426844f1947a318c2e2875489b719dc51086b4898f13442238906895b3764475414f829e1afa124c1db049100c672f8030893f18a44fc88510b6a1964352849e87eb394c1fa449f8e56127a175c2eb0fea1924253c6db0d39122e4288e4f0cb21a941a6803685fb189c39588510fbe00da162c2c502da0bf223bc71d07751166252858106b61fd46318465133614c4217417397b228e422c896082e332c45ec82a31972333c51c847702e205cc37b848a88ef32c41518cb9199e31dc1ad8a3f090a260423b448b842a131a23bc5010d3a269a22cc6eb0b2e26040b98214887332c463b8a3f134e271428041d39caa28aa062c1c90612160429880c503920c240c081d303d2137220fca2311660e7c2108b17045510364cd86db0fb90fd651583550cc907e617581f914261d9425543f3842a165a1cdc98d139507e616082ea8053160451e853103020b340e483090136074c0fc8029095e23b437684d30b7207a442440379c9e394c51587230afe11a401b83788727091c20688c3061a226219dc97910ba277431043178c9a09da17eccb10c421a742ac42eb998a333c32489c710550a8e2b68476851b292c3bb822a84ab292c45f8614845f292c45988e88457292c4598a111121080e5258a11114a16f20fdc335091507ce2348378838328ec5f88751095500d63958dd90cc625e42ca88c302d200243ee8034814f322c6468237046a08c4053417d81a60f0a0a0c459064d04663ac811881eb203c40d8a56817b268c27e880481731d342e340a788aa116c52a4047808e228c053896d148a080c05c8047148a02b451e80a712da228c101877881730a8c25d8748814f011c0538047148a02b451d8a3d143a14c444f8a2502fa019c2a988a3095a1de433d8203063e124c2b888b903e60c5c0c0825513de099449c809d051a0502053ca4b144203d2024ca3b01aa2342023c4a5017a25b43418a1d008e28f45238a450aae01240e085310ec6137c2e0852707e60afc1d783b3144a22dc52584c1094e0e4418781fb013e10e405c80a6817b12940238a3d03e628ec5228047147a291c50e8557017a1dec4598a21038214c43b184df0e02008c0a285c10f72124c4e441d98042163205ec5a5149501d6351879d04c9011e25280470fae22cc51081d5148a154c2d481d90cfe290a023ca1d008e290c29787d7094a28ec19a82ff148e0dac23e88b3144209e426d839309f20e1c52281cd0d9a027c28f4047947629142a987d7094a22cc023832d033a0bfc0ea859d0b420cec03a883d045e050c24984890ca61afc2784075917a0d4451d806712ea14f41328a150b0e13cc11583850fe1011e51d8a4500ce154c3eb877b14421fb450881d505fe0cd42958047028a1fec24385dd0926194c34587e301261f6c3d187ad085a0b8c1cd85a5083d011e51d8a4500ce1f5c508855303aa14ac19a8a1d05fe16dc5f88059198a167c4598a47144209e43bd84a50ea21fb46e881cd0d7635fc2d485a51bca39f4023871f1342110c40889ab17b6024c0eb8c630b46164c156872d0c8618d4239807514760cd4033876c80eb14f41fa404785d628ec19a8a1d05fe07540338553094a22cc51087ed0fd610dc05e8a21008e01d42ee86770d1902f637285330b5228ec19a8a1d05fe07543d486e5017a1f4c28e8005030a287c2ef85c704d21f8c17e476d800600740a38a2c87eb1db4299870107ea064c061821c8edb38346bf84331cbe393c3b686570e56198c2ca800908d215fc73a83df10a21b3c4db8d9511e128b615b89c9092610b23b6c6c30fba064c3b6821c9453379451748eb8cb2244c1a68a2c8ccb165433247d78b4a292a372c0bd004a23aa22cc6e50eb10ede1db800308b116ee1d785ba8a3f023c22440bd8a7a099405e87d70a3e0fd20ebc1250dca075a4feca47013e118c21c4035806a11a201bc0370f2310cc42f46f39ca628a222ccdf91bf61b0c230845913f9107e3798791083d))))) (q (q (q (ReplayFast.packedGroup 6 0xed44368505063e19c42e883e704c614a40418253040628441cf88d3119a079c0ef85db093623ec15782390c8e19e40d4877304d1017e522888500bd01f6252885880bf0ba42d48a39148601f405b8285147219dc5108007148a28ec4048a4500be272403d89ff08d901f65218a39050a33c45ec856d19620a4400380b71476266c5f881d70e9e261c6e888c31b2a03c46bf83450ca211cc7068a43148a017c00e8a470aae10cc7278a391cfa12940ea85a50b5600a42d0859d0bf208cc00083830b760ebc1668071052622dc33982151bca202403e812f00ba19c40fd8263092e02a2119ca4514761694678856d19620a444cd8bf103ae1d3c4c383351186365407883450ca211cc30c85810aae10cc3c7802b04c21bb46f2809b12ca0854181805d1bf237ec09d84610d7e29543998233054102de05b8885148908b64598a11047501764f1805c832b00941168194816f02dc174c5a5149502de2d48a39016e0a1452142bd8a5e21d205bca45110a02dc2d28a4b148e290c5108a45147628e433b880900a9063e52280e50f1e172430e40b797b215b465880f11afe33c41a28007148616945258bf11476291c6e884331b2a29147278291147239f42d484a503aa38342d585a10b3a00a402a8493114e122440488f71bca0ed44368505125a0c7c33885d10ce614a403b8c63064e1d3c4c3880308e6020c1238cc5073e04f40f381df1cbe278c6c485e3145e36743488dd9180e165c19d408383aa19cc2fc84a5066a291403385810aae259418d8303061a1afc05b831b149606142f18a110106079c2e740b789aa09640448a050c0e1f4a044c33500ce155c0c98599043a1abc4c24055800e29140ea8a3b066a18640338089048e093c17c85c911ba1fec2e8861d01661bb405b805510d502260038a3b066a29140338581031e022417487fa831f290c51c8a45094a00a42fc8951000e075451d83350c32019c2c08557085e14cc28e861d0c5a0fb43c78265070a22cc46e819302fe063c329821d06de03242eb86f5124a26d202ac05500a108566588c63064e32e451e84ab06920852142c66b0b5621e210ac6490f9232c44158649037f1bdc2cd41739186286a0b8ccdb19ba16cc43387c3059504f66588bf1024a32e46678a3b17b204f432485fd000a252c4cd8596829b32c40a6415986121f920a8ccb1024a32e41a484ab1056192411b887c829b267c279413d824a32e45ec8a39199e19242fe8a1707e504c651d8067075e17243c786e681d328ec07480e5147219b45218951000e154c29884af0b561f3c45985ac822b20bc31685c281e30a4431c4007800e291452188848123024413240ed8a96238203fc4eb159213a202ecd890d9e3674428897912de0d2a003c5a90b4a292c2d58007147219ac43c40378d9e365473e8885091635fc6f68d891bb2367407840078b4a292c2d484a5154a16ac5228a391476001c51e85310a0a00a452388a9105201fc1ca8a39154a12942d48007147a14c428285ab0b4a292c5228029148e22a44148cf11b9e2fc451d8e0d19622f646628171067e03b46c589010ada0a44151874f0c720d4c3258473147a31947278e7d110a35fc49f8dd9093e36540a64029947a14c4552802907ed001e51d85a5149616a42528aa50b5628e400388b3006e14c4282882900fe0e5201bcc63147228fc6588bd9054632e42d480070b4a292c63b835b0a4e29144428d7f1b1216ac6ca8d9d00ba16d42b682910e9e17144cf84f3022a373c4eb863906a6192c33489431cfa28ec5f88e0d094a16742d084331c9e110c6788e5f11d637946ec80370f0225e411f83fd07b6161c0ac411599622f642b6829105461d3c51f85c5197231dc1ad899f09e628e42d480070b4a292c293863906a6192c52288851afe362433489431cfa01742d588b3048e2fc470684a50866393c2da8de5022a365432b872b027a04c447f86cf10a2217c2ca800908d215fc73a8e5f07bd04f62c0818f088e1b2a02ec007049229142a58aa5148e160402e813d11c1017651c8a3f19622f641518cb90b52001c2d28a4b18ee2fc451d8a4708b2149c52288851afe362473e8c631ba215b4148874f0c7217144cf84f306a625442d5880308e636544f182491bca160412385f91c1a12942a5859d0b42110c6788037003a0084012817f11ae063c2bc87370a6614741b7831b0eba105402e85d7037e158a09ec09b0b9104562c08a3b065e091c51c89510b4a292c678813d0cee1fcc40f83eb0ade21943658150806f36746bf8e4f0cb61cac5f88a3b17b228e427e8dd91bda27e4428848b006e14e420687df0c1e13c2003ce5f17e228ec662833f17b215b4658829105461d3c31c8353147216a42d28a4b147e110c67882eb0c961714522854b154a16ac2198e4f18ee39f44428d7f1b1219a44a1800702e6318c298830911c20ecc1d786ed098e373c4eb8e0d0b6a0854256400797e228ec662833f17b215b4658829105461d3c31c8353147216a42d28a4b147e110c67882eb0c9629144428d7f1b1219a44a18e7d1cbe17e42e289511c1a12942ce8aa50b5616842198e4f18ee291c6e882850b02275c63181810a621bc426888b30a0a045427a836f042a08842eb8dd912d626cc4df800711d505ce6bf8bf1147605cc3c083d31c1a16d46ca88eb1bb62fc428f8a3a850b) (ReplayFast.packedGroup 6 0x2bc00384a5034e14cc2a587ce815f169401788c6806f1f74367402f8b52169452588b3147200bc0038037147a015c52185ab025e107a02bca43137220ec2bb4051962e16f201bc5ab0b4a16a451c802f000e292c52188b3025e254420f813510da1adc01b80c5148d00de52588a9025e066201ac16b006d00be5228051005e00d451c8a3d1002290c4a885f9016a169452588b3094a152c06b85ab12a216a449a4035805e28e4521895101e100be2d585a500a202bc0178a39148619c452584a50a96035c219866b0cda00d42a5856f147a28ec1978067033a075410e8057114e0ed4436807707ce1abc4b4403598ee292c5088777121637446788d7f17b215b437785a30c720d1451c866b17e228f4631835b095215544c3863508e622cc2de89ed1bca19c433a8e5f1cfa290c05b8e4f0b8a0a3c2fc880112a216a470682211b2a25ac01a87c1180e301436d81570db226cc20b40d7947a0ed443680770f9e1abc4a24057894a0aa43fd8057103902be0178a390cd628ec197866d0b4a292c2d5819b039214c44b2859d0b4212942a58505060a229c3e785c9015e089409c82c307d2145c0a7853c80a300bc2d28a4b1472290c51f818f03aa1da451d402f948a290c0288127147a00bc51c8951100217e42f985a5149628443bb8219116612942a585a90b56254452585bd007616b43cb86af01ae1f3a093c0511472290c4a880f18a62072425285a90a0a16ac2604051805e014451c85a50cea06a42d5807b9472292c3bb8a11043212946788d7f198a2f642b685b70b3e0d1437785a3055a261c31a8a43016e393c0ac8131037e2fc4459890b0962374423980f1148628e451e85f910022f6405b8c6312a2164c232899b0db601ec21740f183c601d62198e5f1cfa35fc2d48e0d1b2a01d203dc533082d01462d28a390a62072473e866d005e06fc5f881a919e235fc6628bd90ada16dc2cf8345149628443bb88b31486397c21984a50b52141470685ab051a16742d0890b01e2229c110858513e6291c6e88d951c9e25ac4b381270a621294262854b066a019c3f288dd01561fec18286530f52054c1098003003e0144111815500f60a840ad87bb0d7a1b4c0da83ef14aa0dbc10f838509ce0ef412f85fe824f0a8c2d182ad130e18d4239812703c6379401a412797b231dc093402f99e216940df8bf11472290c0178a3d18c62f6463c835b0952078c2b68a3f0282168c15689871afe36243348cc50b6e167c1a286351286292c50887771cfa16a40a68e0d0b5604f47278e5f1b2a10cc6f28034805f292c10c88b30b5608bc01785a9025d06fe5258a39031e290a0d4c5a5149628e45218a3b12da092a0c7c5a90509056651c8951147a20042fc80b50eee291c259863713f620fc41c85ef0a321abc2b581df0e6a156c2b3412788b2049a0a6c8a913f61d0203acde5006b37446c489d71b3a01d401a8a28827b292c4fb828c81131a9442b8088826f05a42e541318c8e1edc13b412797b20a8c51c887712c6301c60284650db21212078c9f7116608643f7812f0d1d03a6041885081cb151429487ce816f13fc51e40b5947218ac05a40898c522472041c32113f101d66f2865a80bf1efc387405d8f9206fa02dcc63147a35fc52183190eea20b438b827280ab32c46318cc50b2e28f443d83fc80a70f6c0b5839280a3006c02d40379186281438a40318ada32c41488c63064e1d3c65c8a3d029a277c2cd84650955001e0038a45110900a6010802500e9001e00385a51495001e2d4800714860a1451c40078b5200a451c8007148a017c5218083147618642e880e90b92093c0ac40298052230c00e801b1afe2f642b68cb101e20a440038bf11476266c0eb874f0c8617946ca8a39148a017c521808319e2261c47889d3042a36246ce897911fe393c70685b50cb21cac2198e7d0b4a3794367885110be16541bc8469006215fa014c0290b4a292a014c5a91486017c52280071472020c0ea8a3914860a1451c8a4300be22a42d5812f094a39f40148dcf17b215b465880f11afe33c41a28e0d000e18644ad84331b2a291472782911476019c19a85a51bca16d4028826d049e03940ac83c3147a318c18d85f9064e1d3c4c3880308e6014c01b85330ce6141445381310ff6331443a813d06de017425086ba806f2f642b68cb101e235fc1a2829118c60c9c3a78987100611cc5218a39147a17e40038a3b066a2914033805f0aae0eec01b819d00aa0b22029ca3d14760cd452280671152155c404803b0b8e19ec2ee87fb07ce022408a4051800e291430c8a3b0b3a16842d2833500ce28e4521805f115216ac09784a50052373c5ec856d196203c46bf8cf1068a38342ab82910b9217443e78a3d18c614cc29485f9064e1d3c4c3880308e6014418f8671077600dc0ce82c908320152028c619148a172451d833500ce129452185571012063c43188470c5a17743fd8261024e09942b0819302fe014410e805304520d3c52a837709ed020e454888d076a12943a44055843a11dc4c24037826e2f642b68cb10522318c193874f130e017c51c85b51bca2fc46ca8a45198a0e7c09e81e703be278c01b85e30b2e1a44603402980be22a451c8a430b5604bc14284a500be22a40038a391486256c52285571476019c19a85a500aa16842ce80290926229c24488090bf2)) (q (ReplayFast.packedGroup 6 0x281c30688550eae171a04ccd7f005231dc521830500060afc5f8870704da318c4de825f147e28f42e281a70c861c4472f85a514761d443bd85ab1c1a33142db88111422035c0938443045615747278dd117b6277c45d84330b4e18d44d3860b13ae0b0c6ca8718806f0c7c43c8a3a801708fc0d04003860a290c01b85ab001607240018879063e129429885051166184c0a789c30b3a16844b6830f148a03b42e480990906057428b83850e5100de00581c9061e000c18285ab1476034c19783010b42167412e825b094a14c42828a4514760cbc069830f11ca0b2c28b815d0a7a1fe445388e680170c143bb8003148616ac1828a3d001600a451f86050b4a02e45228de50ade36546bf8cf118ee318c3fb85c50eb2270c5ed835b0baa069c4c3826d068a18d42198e4f1cbe22cc70680bd17de00dc18285ab0b4a27ec10140379ba200dc3e082eb0c8102f63ec8002817321e433e88b313ee1bfc4dc868f022616243be84a50a1220ec41880bc8017000c3ec8a3a80070c1445985ab148600a451f8003094e25b405c85a5045e083439440038052290c18288b3000614c42d58777094a072428282a9142212c46788d7f1476034c2d280d70ec6086451f8a451b2a002c3da863308de09da005cc770baa27344c388f1024e374406b85b7198a002c1a28635147e04c472f8e0d117602a44db8a2705fa21446f286ce8433051c0a284e080070c143bb8029147e284409888b30b561294521830d10f2129c4b680b906ae206433e807700f2067c2fd8a450432193c4b688b30a961ca4116842d070a209400184ef0ad227f429e4219843216f2186cd7f19e200a463b85b7198a002c1a28c630fee28fc51e85c50eb217544e689870c6a10cc2d58e5f1c1a2fc411586490b4a035c0938e4f1ba236546f2803685830b0451e43058b4a292a181cd950e3102e64b680b885fb393c219816881d3248c11c81d901d10bae50885f0858317dc1fc40e981d205a2154c2a30e0e09be5ed889317e108ae3838c77147e28f463185c5137a1c3210cca3f10321ddc3c987e683eb26dc0df86cf03e721440b4c72b03e501f66f68046805300a452385a514961ddc4fd822a808f18ec16040298b5200a40ea807d148900a60148a3b0b4a292c0b4804714860cb40ea85ab10f20c7c30b416982d2290c0ea807d148905a601485a51496284451d88b3119e193c3bb85ab045608bc43c820d0e9a07843c987aa81af292c45980d6821b2fbc63189bd123e04320a9c9230339050e4548972823321b43a6410d97de28ec4b081f502a500a602387d90052291205bcc630fee28f436782231bf237ec29c87191232166c08c402980520b8c0cf81d5066a0efc2a987eb0b4a292c3bb8a111166034c02385ab045e035c2de84b109760c2c3c989650f5609bc329864f0d9a050c0a287d2809b1bcc21982188073269401c85b0808721643d840298b4a292c5228043147a1ddc252879b14860c3c0144043948a075403e84a50086013204fc239010637b4428837305521a9404489db113901362d28a4b0eee02ba021c0470fb2167452185a5149622cc522806701a60cd40ea804714221ddc18589650b56168411584b1005209bc126824f0f2a1e643c985c904ee19cc329864f082a121c025804d122e21a2014c5ab0b52292c45980670a9a034c19a81d50052237c1da8043016e008c04f81450f7204344b680aa8087034c0a3804311ce0f8c4e180aa806f23c44f1871903ae0b0c39588c302d200dc0f942e9936e365447840b7815e08ac3b180b685970e0c25c42c986de135a160c36d05810b0e0ec872b12b203a40f942c1869a07ce1ef885f03e50abe0b588c50496240a156c24b0c4108661aa81f3842608640f942a98386199c0fc800908d20a8610984328527192440a8254851b0f7c1094285862a2792136c5d513c9097e10e85d484ab2744160874b0bf9092e0b588c31295088e36780830b6a088a11cc923141d08ce2da81a88453365438c4225874a1ef2111cdd112b107666f281d8843f2744279414d9962053410a4115892604520cac01d004206520a0c56d02820a8a10ec70700b21f3210cce750c5d084e73a8a0083f7362c33441f99cfa16520f1c9d30cb5076632a865a83af11cc32d41bf93a6195a0dac6550cad06a632a8658834f258c2aa419d8c461a1a0cdc6231bb5063e4bc8dda82b716144c98a1882b3100451e414d829a07e205ac14d016900a600e802882af00943fe4155803607620a9c7890e4d053e12d819a829b01ec3564037806e214209ec5b30596255a093ca4b13f61ddc10140f1800e221452240c5818a28f206bca4b14221ddc028407b83ae0a8a003c007148901d65258a2104a900be2a583e6800f00bc1288075000e00bc1298a4b13f608aa03ac07504a200ba03ac075048e00ba03ac5a9000e28e452588b3148606fc51d80d7147a01d422185ab025e01ea03acd7f198a2f642b680070b6e167c06b8c63064e168c4e68643147a06fc5f88a391ba200bc63c835b09521cb431a84730b5604f417d8e4f19e2078c03a40d7839200bc2a588e107660ebc37640b78b0a1ea205ac4710e260852028ca4b00a2173a003c02f04a6001c12880af949622cc50885ab133208aa017ca45148600bc51c867712a203c451c85a9005e16945258a4312a222cc33b8a210b5a) (q (ReplayFast.packedGroup 6 0x1a9c321865109ca04ac17d8cf1130e0ba405b88510131061e225844f0996103c053412b948e1604051888b0516132c095844c82a7169452588b30b4a0e7c58b8164822716941cf404381e2054c02188b70b4a044c0c38a450e2628f4011859b0b52292c50886610e8207ac3c385fb14860e941fd8381079219120c3c15300461c4c51e859b0226010c2d28a4b116e27c44f58187142219120a9c713147a05dc08980430b4a292c45b8a110be1044e02185a5149622dc18581d514760cd406981130786094c508874113e227ac51d8c8b191a1c4c51e876f0eb6089c374882d071a054c52241138e2628f40568a4480cb19ec522404380ca169402140658b4a292a021c8a901920c2c3898a3d0eb6323464582270a1607544568cb1062a20b44e08065031a064c4fa8a45015a16a4678817514762fbc4cb8405043a2f6c3a78069042a261c3258d951096010c12e8cc500aa255c4af8159035222142028bdb1c1a35fc02d819b1226044a021c5a903aa037406c831f095e010a0d7c52f1099064e52288a903aa01940bc85a9142216f43c2817514761e1c2fd8a430cc212ec42c418d80ca07543898a3d12da28ec0ba80ad14890596508816480cb22a43898a3d105a094c126824f142216f44f889eb148a154c2e482f905de0194249818707e228ea032cc8b1152094c50885bd053e2914127824d0b92154c3e781d50cfe290c4a3853305de0be40c68065040a1bb41c18583098613ba0c6ca110e2628f43ad8c8d1916089c416818d0b9207541ac838110d210fc02588ab0bb6232c15b8834831b05f40bb4187991a322c4b8845082fb0adc11e41798f0628442de4175861605f20b2c4210b79054e033838b11f60ada052ccb10149053e4b686030c9e1b02098c5fd0c9208fc2cb41019166193c09840c7889e01cc04a8100814b2564157814e80bf291c35d860f121206dc2f485850fa101764e8805c802f07ac21e4013818e05fc39f400f9496004c007801700be28f40b280f100060c3c1268175096e02942c2873902a502966788a3d049a02920a9c1e9001502965258a2103fa291c5088783115216f202fc0f10006093418581791116291c4a38a4b115233c40a98a3f0e3e005c007801304e228840ed82490946067c1948a110f061ebc0d785bd0b0a0c3427180a50f7e061c52388a910da1274442839d031a095c02f418790aa22040c386b882a733c4064824d01e205e4185888b1235049e18f868312c903a60a980e881ff292c4fa87cb110d035e5258783142222a45108050817f28ec32782b30856035a003ca21000e28fc3c18a1105f602fc17d80f1000607f205fca3d088628e4051800306161be432e8585116616f205dc0bf01760a02003c0070193000c07840078aa6073c51d80070b4a028c51081cf14761e0c50881270192161445985bc800f28e400381d50402110c3f540c99442064c2a980670f060094010817f0e8a129427d8335038213bc07f83830616202c30c80c301910706185821a824f22cc72f8a110f0628841788e0d1962073c5f88059052228ec3a8867717b601ec3a78639100e20b40128021003a09d402885cf0b7a393c10184bb0b0a144c0bf874518c60c744f480ad1bca0cf40e08d7f053a37442798643198a18d42cb89a713ae075c395866303f20024234821307be21440938d950e310bc62a98021003a09d449789311256248402885cf0b7a12ec2c2817f063a064c27d842f09de056c29983850f8e1b8438d41cf8326155c3c18a11144222cc467838509f626c427784bb0b9d0326178824f039d030e06180c8861b1bb4419826085a71b5c20382d28053049451f8c770b8a00a2182c9510905057e069815e85fb11f42a142e185221d3c35388210eb10b2e07884d1051f000c0fe83630dd909e61108079020d05ee51e817b0392160417080c981920a0212ec2470cbd096e5f78a3b1962095432487f5047f285c209422f849a244202eccb113be0174279421f9962016414887070e9e31dc51f8a3d18c617144de821e84570c9c2fa8003196108662cf86390b6e32c4148409d813a051408542038b021b220fac0d508ea042a0f9ca4513ae0e946bf41d9854a20444b24169947a0b340e240158ae20052063c0c71275038e1c8875301c6163a0aec433042505664af8157940625340ce4155837e1dac0da403d98ee00f451f40098b5600220a7c95f026f08e44a6895882631b8c21640038b52000a093c6cf026e088a089c8510131035e368838e8007000c5228884817b3794501822303b207ca05ccdcf136e291c119895902d216d420840999cbe0bf203ac0630c7d00f651e8c631281000e2d58003148e16940934029937a0952005c531030224dc378400380160c3c2d28a43060a000c15f8a3b05fe22cc2d5803d094a072429885051292210c473815501ae09e43b187a8801729140148a3f148616ac18280030ef6129404c8a3d051e1fb438f82bf147622cc2a588e500ea254433b84db0bf20fac21d83d5102e238c4b38159001627b4355407597b635fc0148c7714860c1400182bf17e21c1c1368c63137a097c51f8a3d0b8a069c3218a3b0ea20e845068635013216ac2d280751bca23942198e4f0e22397c7068d9511e20c2c123812702ae374430780a903e901d651e828f0fda1c7c3bd88b300ea222402886ff12fa) (ReplayFast.packedGroup 6 0x2ab405b415f8616057a01bc0e1006e292a0aac1f5147105360aa8a448287050c52540b5816a0532062c0030189023604680f0801f003c522422f800608ba04dc00301350a7600188268513000c2a04137826e29120acc15914890a1e001890482432fc40908bee84b3000c6588291062a1fa463b405d99620172034c74f00d2102a014cc630051053663b8a3f0fea0532004c25900110a0663c80c9133909d663c80c919620c52001c00301e109c600180f084b31694234406580ca292a095c12b1495095e4528a4a800f001c525417982f2292a05fc0bf149505960b28a4a84932844525422d845a292a11ec9c3149508ee2538a4a83ff07fc52542378886292a11ac725149508c61588a4a81bf037c52542278a4a292a112c3a7149508862028a4a84370a7c5254215912e292a107c8f31495082e15f8a4a826704cc525420990b6292a103c3e1149508163cf8a4a840721e452542018faa292a0f5c2a7149500ee01d8a4a83d3108452541e58782292a0edca07149507464bd8a4a839f27ac52541c193e2292a0dbc785149506c63c38a4a835f1e2c52541ad9152292a0d5c97d149506a651d832f13c1067e522854b0b420e0415c877e80cb1a0c4548064832703c4001824f0db9041e2c087d281b30c2c04b80d9020d06366f285b512a5061e32e89d882c719740b141778a5210ba0b4c8b3094e18420a9c04b0bf21a32063c65d018d04ae6318c77147e28f4027844317b504561da83850efd03ee45a80fa822728f451f85c518ee318c0848cf10d0619dc51d8bf117b61d442804109947a28fc2e28c630fee15d463b802904aa2fc437d835a820b1c64052407d9bca16d403e40fb821206e40d740bf809207441d140798a62060408286f0808728ec5f8875100f5002e2d580f1148a010c51f85c5147a0724005824d049e1724076400b8b4a03ec0218a3f0b8a28f40e48003061216a40058043147e171451e8079017e03ec52581c900060c2437589f50b9a12ec2a582251486251c2928845120e14c44c584df041d002e0c085af0226161436e81e90015044e03c8043147e171451e81c9061214ec52189470dd620b41398d7f011a373c7278e0d149602fc456800319620c54142870b0a1627042de85cd0e7a07ac67883450226251c436886f03560df2089c79f028606b451d8bf10ea21f6410e8cc50e9e1c244ab89870c9218d41748a270e56044c310872717b604bc34a87248227383411c891310a2040435286291b2a1dd2080ce4f009903ee4518078817f28442d28a4a801712bc005409d9422292a045c2510116292a046c0a3000628f418482cd0b0208bc04d81c480f3010c51f8a4701e2028c00185c5147a0c2403c8907045e093c0b44079948e01e40468043147e171451e80f10006169404581fc806f034c01b408d8b4a292a045c2531422014203cc8b30b4a292a035ca4b04a61594508404380d612ec05f804304a6094446c8a4a808703c4046882d0e2628f4035808b1916027451d80bf0976010c52380a306161d6c646822701f601e42f8823b119e05dc2d4841b0f1a049c10382090b4a148c330858504b2112207dc8b305122b2c52540eb9166292a05fca11096a292a053c30b0b520cb40938932813b169419a8a4b1166284425d80a70b9d022e249896d14762914069855311ba02ac033808b0a460452035c0c90086291c07880a3061607543898a3d0b8a1d6c6468c8b046208dc41689c10b4a292c035849312da28ec522833501a6154c46e80ab05c6019c329808b0296067c5088115075e0ecc37689770b3a168452a857d0a820a1c089406b8b4a292c5088713147a1d6c0218a4701e2169418581d500d60cd40808333149622cc2de8585011a03ac05f80d300f2028c416809d0e2628f42e28430813b0884441809d070e166c29b80fa82270b6c39d41018e2628f43ad85c501e203ac2d28a4b00d602fc06983351166075421885c6817f0cd445981d5142202fc18586830d620ccc3ec8100817f16a42e3406b991a322c1138713147a1d6c0218a4701e2169452588b3011a01e4075830b0ede171451d8113063e1a0c340825d142208b41758409122a24342d4893d129e03d408081b1017e1e1403581e4822722cc2d485c681d7290c0ea88591489029e18581d5066616a4499408d808603c41da808d014d02de12980ae814f291c521847d01920c2c6468c8b046220b419585810b3a14bc1b583dd007e1f14105811f012a117c127854711dd02361da89c1105a1b0c6f280c90086291c07880a30616374438988ad19620c541428c8d1916089c118823710de21b45228d9504e616a42c0859d1c1a16942d08a4b011a034c070831f147616ac43c408d82a6044c095851b0a5e02346bf84790ec221f42a08cc50d4e190c32884e5014e154c41689c105b204a40d040a7904e0bec678898705d202dc4288098811b03c40218a470b3a03242c080a3061602345238c8d191608c421480a70366115c399408d88920da407584cb046a0a0c23f8281011a1bb408589c30f4904ae2a984a50f9d044e11b8c8d191608c43898043148e03c452281530aa616942d0859d019216042d48227105a09cc4e086c301460c2c456812b0b4a292c45984bb022504ae3e781870d4235fc7068d951bca291c051830b1ba232c418a828508f21d8443e8541198a)))) (q (q (ReplayFast.packedGroup 6 0x365400382ff13c60abc07884331cbe2f6c65885011c9e37946e88a47110a35fc38c8173037e0adc6f68e0d008e11d403986c2809303c451d80d50ade012424681a904c9032e18c80f1148e160404980a3019605fc17380c9006228fc38f82cb094a13ec0ca81b91486183409c8a45057e1e644aa413981e2291c2c080a30196091c36540cb81e200c463b809117e2097c51f80930b8a08740648c63137a069c6f2826d14761d4452385811ba2000c10f812b06a6192c06584e5055e14e4522813913ad032e07880c9006228fc04985c5012228ec3a88bf1000604ac10f82370616291c0518dd11b2a278c0788a451b2a15bc17f8387058e05546bf8e0d0e32032a09cc1cd1afd032e0b982b6819303c4523800305f607f2049c0eb05960c3c046409181e20b2c1858683000616a452385810146082c0ff896d14860ed4112852f06d60ad41ee87c5022e0bec0c340818cba024203fcdd1115e234c2f3403181020cb40188335147500c63ed80f1148a0cac0568a47000e37446ca80c919620cb45f88059052226a41948d7f010219dc5ed80430e9e190c174854d0b523834342824906320b2c0cb84a501d6379451d80cb09261244244803101020ba42a68249061203ac32987a311ea0e14106807f10aa0aac0f081e480631b340498145070e1b0c0bb84dd085e183c2f2835109ca318c29686e3056e275443e80310e05032e078832b015a291c003832d1476019c04082e90a9a1a14252824902721fec17b865301260e1c3d1866e810303c412482e901920b2c0cb80eb065a28ec195832914860cd42d485c7092629142a980ad00ce291c42780a3000e0c2c069822f01960ed423385c912920202196c329148616a4105432b86320052194ca4511090af6011801f06ce0af2019c0f103ba00ca190ca030465028652380a1121d021e2d280868217169408540c78b4a031a032c5a500c904ae2d2812a813b169404e41698b4a05a452540078b4a001a06bc5a501ad05e62d28178817f169405f41018b4a040201bc5a5006d003e2d2800e81ff169407f41658b4a059203ec5a500f909262d282488133169404c40e98b4a03a205ec5a5017902e62d280b8808f1694023404d8b4a013204fc5a5013d00e62d28038828716940a140518b4a0142057c5a5015d08b62d2822c825f16940978a4a847b169411e423b8b4a08ea0ffc5a503fd08de2d28236846b169411a42318b4a08c206fc5a501bd0c6e2d2839e844f169411342258b4a0892110c5a50441086e2d2821a86331694463425b8b4a096a187c5a511610c362d2841c842b169410a41f18b4a07c20ccc5a503310b562d282d4841f169410743098b4a236a105c5a5041504ce2d281328413169410442f98b4a2242178c5a50cc1081e2d2820685d7169431e42058b4a0812101c5a5040508062d28200842316942a441eb8b4a07aa01dc5a50076092410841e98b4a07a20f2c5a503c907462d281d0839f16940e740eb8b4a03aa0e0c5a5038106de2d281b685d316941e341b18b4a06c20d7c5a5035d06b62d281ac835716940d542e58b4a1262171c5a50ba50b662d285ce8597169446042c38b4a16f215fc5a507ad0ae612982470f4d056638c88f11bca05640b942a18eea0a82159c6350c16059a156ca471b9e275c0de41739bca05ca119c233055d088e36a8a3883ef29146ca81f6829f1b140a741bf996208e40df895882e7088c0b986ce8543066c15941c38386199c1508008852f13940eb86c313ae201c32442939b2a257a109cd9513c5021665885f5010a095466d8cdd13821c2c16d41f79486360420141e38872075a0acccb104aa1c640ac82ad03c5074e0e9821283eb07d4146405b998a015402d4105996217d4149810480b735fc65887750496016a03dc05905221d3c353823f00f5060e0648cb1030504366628cb1021a07da014c0291479095e6628c77147e2734353897f0eb107de5f78a3b0c4208fc02a415d9c9e1bcc3c8815d001107166588255020906fe1258514837b16d44d641679bca06fa02fcdab10e636ac438805e81cf16d45134093828e059c14b401581e2032451e8619012615c400a80e6812703c40fb8a43011a071451e81bd0b56174404983b50409071651e8770837b16ac2d2808d147a06f407882b9147605d430c824f04ae094c12485bd0b0a039e51e818101e217440e280e70a7d0ae604680f103ee290c51e82b9147a1dc215cc143076a1742046c08d148d0ade428836103f10ace6f6808883c7280c11141bf837e078c2da8a0a856316a470641f99c9e397c21981f8855f37446f281d685370d6c14d89bc810f28fc63b8237010d060e6318a3d064e0d6c0c142a7861608ba146c27301522572128c49312da20f20faca170c49033e1c8895103e902760fe8253013a0142063ca470146092433086a90b0a0e5a042c9a700162582027ca3b17e21d440274081948e028c06780850102031a0edc5310595042e0e781db0b79041e2c08073021611fc08341f98cc60a3400441838bea0a4a0bec9b70b4a0b0a0b6c16d030605f2063c0c70895036606c8a3880d709440354009801216940fc405b80b6291212dc2e510c2292a0a8c0c902a105060a0825a807300e4525414f9032053a14fc003061905ee001817a80a7000c02941cd839a03c20fac50d1471004e00980f0816f) (q (ReplayFast.packedGroup 6 0x44019801f0d8616ac2d4830d084a091400385a119e238346f2816b004635fc6e88a4701a6000c6588cc50b3a144c1b4808f01e2291c1b4859d00460034008801f0b5616a41868423003202cc2128245000e168400180a301a6045c213845d08aa116c08e822d00fa04b42948087066a01fc0fe824300da09f2047c7c508f229146ca869b0766018c63180d10fee040c10c829117b60d14193822b0bca2734272898711e226dc367885106e6023c43e86490e3225646f686a500120cd4032815c81231604229811701f229141d9806308890026078800719e2318c662822b0c921c640018cb10fee0a4419389cd130e23c44db86cf10a20fd431087750011023e078801f01a604b429484070a1e1514043827d066a090a03fc0eb0492022c03f408781e203ac185824912ca019403fc21b09ad01f607880d30616295431883250222009c23d406f81e2152c1c0801b147a26e41928a3f0046007c0018a4701460c2c445828b097a14f40c282c105b613bc0d081a302520b7c0d2406d8a8a2912019c55101e200cc037801b079a16a4523847d0006028c06980eb061609241c38543058e16ac045805100da031a019c0f1000601bc00d83cd07a20ee41e28033148e11f405180d306161604350859d0f8a01f40788a4708fa1f1407c811d09ae14843bf407d870e150c0b180a10366115c04786ed045a03bc07880d3148a1dfc366854f0a8a16fa037c0f1148e11f4051830b01a603042a8854280db04bc0e881e8806700cc522401b8b52006a032c0f101d60c2c18085ab0115006e078801b148e290c23e830b0146034c2a88542807f28fc0038cf1000632c466280290c92060c0848bf112ae053c5ed401b803603c45218a4708fa034c0a2858106d61f1403e80a1011e0bb411686cd1489006e0788a43148e11f40af803f01a60514032801b00da03c45218a4706be11f4001830b0b021f14177809480db1bb403e401b81e2006c0038a47148611f405180eb06160924180897704a60d7c1d485a105f2161422480a107ba047c047822d027e1b3423d849500de01b203ec0f1148e11f4001830b0b020dac04a87c480cb03c45218007148e11f405180d301d609240ea8335075a16ac0ba897704a6022c10d835f07520be42c283dd0a5e1f14058855f08c6023c11686cd148901760038cf1000632c414282f31005014e078800319621fdc1488cc50e9e1a9c0928cdb17de099c0ba404f85420402024c0f10c4208fc4e7404782b20ada018c1811081003e35283111bf2263c6fd400781e212940038531008e035c0d682e9059609241618585098a09c403c81610de229140188c770092019433d83a514762fc43428677148635fc1c38bdb04461bf42208dcf009e003c0c985c8809f32c418a821d0e9e0ac44c38069016a275c07381bd056d012625280070a6229142a587ce800f03c40188a3f147a001c1658a45110a35fc02381ad1b2a05e40e781c1046e2f6c17483d504e217146318c7700a625ac4b6838d14762fc402787510e320122029c047000e29144428a43128e06b43d94049806228fc51e85c504e232c463b831518c61fdc3ac874f0092021c02e8d95000e0b2c52288851afe23c414283531006011c0d6817903820ba41ea8a43039e23e41908a03094a19ec2a587cf046e2f6c66284331cbe014c72780bd00fa38344ac818f124e373c03f8775112a05c428a40498092290c4428a44809316a407880470092373c1388053196200c463b831518c61fdc51f8a3d0b8a1d643a782851c1a36546f285b5041628ec5f88751043e04ac1a9880313c6212c064404981e209c402382cb0b0202440248247017e03c413880910146014c18582ff050e032c078859d04e2160405182cb000e02440248247053a0bfc1858047035a08142e383b5148a067c12880cc8197290c15e82fc817f28ec185806501960334247882301e1024615d80f0809302440248a44812303c413882cb147a00c451f824701460c2c06588fd08ea02442c0804705fe264406f80bf1489032e2b78a448123001c023809081930534049c1bd056d02460d781ad05960b5446a887e80a729142528047000e09c40d682cb0a9619ec078830b011622143e78a43099a13241138282800f011c00386890d1606b416587e103e1002609b83110c4e0d5419881d30011001e078803118ee09c46588285062a318c3fb8a3f147a17143ac874f053601741a981130c961a0c51d86770b5238343428047035a0b2c18587e1012203c40188a3f147a17141388cb118ee0c5463187f70eb21d3c14d805d0d0628ec08986770d0a001c02980f10616011c06a8dcf042606f2029cd7f0605001e52280f1006209c46588113147e28f42e28c77062a318c3fb87590e9e0a6c02e828506a6192c064830b094a1a0c51d875117e219dc5ed86850196084c6e780a30b02024c6bf860b1406092c28a8cc5000e0a242d08052819706f40234091819603546e7821301ce024412440cb808e16d46bf860b1b2a032c6f2814c81ab12942c080928193011c0fd8293019208cc0de80cb8b52383415b40c982ae2912049c0f108fa03ea048c051056d011e0788a47012228ec04980cb006231dc5f8821d04da097c51f85c50192318c4de81a70596000c10f83530ea208dc5ed8cb10a02192c075830f061633140518dd1148a) (ReplayFast.packedGroup 6 0x2c2d5859d003e144401781c5031e373c02d877506d20484310808705ba1cca017ce0d1c9e1cac0418851031a0572015c0f10c7e046c00380f101a60c2c2d089650b561674288852f06ce01fa00fc2e501d6066409a8164803716a407880031962006c63b8a4500ea0ecc3048a3d18c61fdc2ba8cc50bea077403180d10096034c015826b001200fc019801f040e2f6c1fa80af01e20ecc3048c6317b60d6c03a8d7f000632c418a89cd000e33c44c3860b050a190c31a8e0d0b6a002c6ca871902b237940da82b6803f03c403a8a43147e00244a381dd0766182451e806301a2012c017816917e209ac1318033006238346bf854b07ce125c139800719e2365400f402f9486251c41c886d005d00ce5218947036e06c40f48077107200be01785d6806303ac12482e501fe06ac171401f800632c463b8285062a1c1c4e686430ca2002c6628c63007a087c4de88f102ce00a4023401b81e20eb46bf8a4300c20cd400481dd01a603ac0018cb1061609246628a451b2a0ecc3048553106e28f4631804b015a1fdc67885a912ca01942d089470b56162c10c8291068a38342ce87b304a60b0c16c800f127a086c0b681c10bda21b450489870c6a23c4006801181d609244678214801b03c42198e4f19e228f46ca8a451afe290c00181c7022a397c429837505a60d044c18649060e1c640ef81e7017a17842ec82730ece1a64189400981e2034c1858a470146006c0068387060a03c400d8a4701d616ac522800910de21b40b281e90636161405784bb00221a6c1478030802303c418580d3148e006c006838700060024437886d03d202bc04680230b5216ac522801f01d60c6c25d80e51b2a167455285a11c1a001c6788de5006635fc6e88cb1198a318c3fb821905220d14008833500ce154c504803901e221bc43681e90616092409d89db01520edc52a8437068e125c3df831700ed00e600785ed130e23c431a81e308721b3c15b4011800632c463187f705223654522800719e237946628c770aea0b842fa8069130e23c40f18439013221440b986cf0e3204ec235400f81e2000c6588cc50bea08ac0928bdb047a2fc2004c0f1003616a42d58d95148a38340038cf11bca00341c380331afe374406980eb000632c40058cc5098224f4309849317e202ac02c870718ee0a4417085f500d2261c47881e300aa28f4631804d021226f438c810502b237b44288373001e03c40038cf1003616a42d58a45001a0e1c06980eb127a124c30980ab18ee000c6588cc517e2016417089870e0e00cc6bf8055009a13040848d950016318c4de8159052201a46f285f51ba223c40f18e0d10a20dcc51e8a3f0616291c008859d154a1684124805100ca26e40d88325048200e413f818b025e18045ed8883015209cc00484790a05003e0ae828d0d4a285c29c8621001d015607885ab148a1a6c00cc0f1148e028c18585810032026c14f404d81d6000c6588cc5007a09bc1fa4039826626e41f282628047054c078401f804603c40038cf10b56291c00f859d0616000c051822f0b0202341da8de5001a0e1c0198d7f0036374406980eb1962002c6628e0d098224f43098a451b2a124c5f880ab07660ebc2e480590e0e31dc37686dd052201a4145896518c6042410f803d064a0cdc4de81f30e32056401a80a503ae21441b98ded02ba07d4044401f81e2006c019800d070e007c1da8d7f1ba2291c069875101d6000c658830b0b560c3c0458cf112ca096419a8325066e31dc01c83b1148900e670682a90c2627346ca806917e2261c38c81f30c1608cc02680eb049201440db808b0072015c062404d97b6220c2408e5f01e203ac1878cf11bca000c04f809d00a9007e2d580f101a603ac185830f0116259419a83b5003e008e1d88a44803f31dc075824900a206dc1878cf1000632c400582a90c2609545f889bd0446319402b8038802303c402586970d1900360788a4701460a9c078801f0d8637946e880331afe05ac2d585a9001a072451e8c6303aa31dc0038cf1000a000c65883150fee095c4c3806d0d9e008c14283450bca1394706885106e633142ba85f5007e072c06980eb061629146ca871912b237b4352815d011601bc4b2400d948a03c40068033003e1b0c2d585a9000e33c47068de502d6008c6bf8dd101a6002c00882610032318c03e800d002209841bf85c90b3a00cc00f86c3000e16846788de502d600146bf8dd1000632c46628c630fee0a446ca804d0d9e26dc47889870d4e095c16987fe809b37946e8801f0d8600cc6bf80230b52318c0038cf1198a1fdc10c83450bca1394706885106e603c400380d3009a0cd403281f8809b00cc00f86c30b52379402680f1147a00340088261000216ac00380d301d60924045805100ca06c4357806e809b393c00f8c77198a000c6588a3d18c61fdc2ba85f5007e38340b58d7f1ba2365438c89591bda1a94026407d8fee28fc63c827505020cd43ac834500ca27342f2898709ca01b436782b680db26dc6ca88f0803303c452380eb00060274166401181e2291c00185810066007c36185a9000e33c47068de502d600146bf8dd101a632c40058cc5049e1b7412c817518c626a463b87f7068a1d6412b85f5130e00fc31a829713ae1b3c42883731b2a1c644ac8ded0d4a397c0e1400d81e2291c04880f1001a))) (q (ReplayFast.packedGroup 6 0x290c2d4800d047a2f6a007c0f10006028c1858906801b03c46bf800117de000c65885a9000e33c4014805905221c1c4e6898713ae182c662803d18c631dc2fa805d1c1a04340048923010608cc15b400981e200045f78a3b0006002c6628141009208e2000c0010b523832000c5a9001a290c004858501d60924000886f10da07a43a0400181e20034521801b148e251c6e78d7f198a000c6588001100e187c0038cf1068a034c00782590d4e261c31a830b12ca0cd400485850ea203ac12485ab05f20bc40a18205002206dc0d88bf10bea19244eb80e7003a2f6c3938621124604dc04188510042062404c839a8043007c04c401d81e2291c10287a10d2a08d200dc0090b01003e12480eb001216141298740801b29144424009801a001c6788cc5000632c400088070c3e008400e85b50036002401180251afe0d143648c630fee0a443538987100616a4706804b0c9216ac0074025910a2912011ca45110a290a00dc0f1148a006c1138a431109006e078800100060c2c05b865c801b03c4000830b0006291c051865d01d600242d5808a801316ac078800300020c2c05180db018602ec0bf81bb059e0074012857b02f6167432e825301a603ac124821b05860c7426c815b122e290c29985290dda168431887330ec20c140888023004e00b42ed8a4507fe12241e54001948a22142d48000800b03c41858003099a13241414001800e33c46bf80031962003463b8285068a0c54005800118ca1fdc3ac89cd130e18d400485b51bca28fc52189471c1a03ac6628e5f0b56005c6ca8bf111e226f44b0808502b21c644288005029a0dcc00f81c3025e06345ed84ed058a066a002ce0d000e33c40018cb118ee0c540058c650fee1d644e689871afe290c4a38d95147e331400b8bf1137a02144b08285068a18d42da802e80030034521800900020ed4437886d0b5629142a581e91b2a16d40018cb118ee0c5451f800719e2290c4a38e0d1afe03ac1248cc50022005c028831b139a01a45f884bb130e1f3c2988c63007a00a40184001801a28fc004801b000203c40068a3f00360024069830b03b22064126824f0dda2fc401d80031962001c67880050052072452285c901d900162198e4f1cbe001c6788d7f000632c463b8285068a0c5452180eb055227344c386350b6a3794706860b007e010c310804d059a011a000c0010e4200142d5801e800b28fc3908cc5000632c452180eb055217d40038cf1128e129400285fd009a14c40c087310e5e175c2d5836f1072083c0b240058866393c72f800719e235fc0018cb118ee0a141a28315148603ac15489cd130e18d42da8e0d0c1600fc02581db009a010c310400181e2003451f80091486251c00d80d301d60c2c124803304a600044228227011626e4099837b02de064408780ff070e193400281ed073209a4494861a800303c437687510b560004127824d04a6001c6788d7f000632c463b8285068a0c5452180eb055227344c38635198a17d42da8a3f128e38341248017127a0814161810b148a36545f8849312ce25ac0e084350a9617241c183d900e21c1401589a50c922f6c1118727005d00ce078800719e235fc0018cb1001a31dc1428345062a290c07582a9139a261c31a8cc50bea00242da8de5128e383401985ab148a3654478803903fa373c2728439037a0ada019ca430012251c019816f0b56007a019ccc5000632c452180eb001a0aa42fa800719e201342fe8c631afe31dc1428345062a27344c38635001216d451f89471c1a16ac00b8d950065012e6f280479b9e0ab427282b6808735fc1258229017900fe2da8de5124606740da8092807703c40068a3f01a60c2c05b81d8807305bc00f403397e200c64de802f8c163794001800b029a011a015c4a50f92290c4ab853d027a17ac16486de802f03ac309820304760462008ca3f128e03ac124870705462fc45ed88190462088433585fb0d66005c01d400d81e2000c6588a450aa6034c0ea8007066a019400d8977075e03ac0ba82490b56086c0048a4300ce00340788a4500ce006c0ea800701a60cd44bb83af1b2a03ac124817504a61d042c280651c9e16742d5821b0b4233c45218e0d1afe33140a28387028e1444307851306ba01e41bf84d518c610fc02987f705a6261c10c800f0c920bcc31a88f10e32397c05e400d802215cc46f8c630fee0a446788d7f198a16842ce8385087e0b4c30f83450f9e14cc4a3893d02da1ecc6f28d9504a61d040e0800100d638342da800f0bda277c324863511e21c640a6802b079e0032015ca03037a0ada00dc0f101a61d4407580031962002c1248cc503ba006c0a58145070e0524307802b1afe00bc19a806101ee383400385ab19e216840ba8065043616741298e4f0e8214442c2807918c61fdc10c8345148a36541d98553106e18b44f380fd0246021c26a8bdb13aa37945f8873300a6010c11581510b2e13cc16e82b30e320564310872b10a2013a017c0f100360e1c0158d7f001200140a2860f03ba09ac0018cb10016331463b8285062a29146ca83b300c618240688a3d18c603f43fb8bdb0aea095c115835b07ea190c27985e511e200bc246854b0c5900be6ca8d7f198a001c67881830e320c8450180f11b2a35fc662800719e2060c38c85a118c60d6c51e8a450292052c06987510006) (q (ReplayFast.packedGroup 5 0x3c2fd81b7024e0b6415281e103d5003e2d5800114761a040758249001e16141788165041a233a007ca4301e2000c0058001147616a4335830b063e1b1c07580090b56004430983910d02003400f861903aa1534252852f001e004c426804501b1004600483b503aa15341d5400d802a03c40018a470b02028c0058001147619ac18f830b08fa0b1c0068010802b290c078800903aa000c5238581014616a4003831f0616002c2d58001147619ac33e80eb002e06dc03b861301c60054182401781e216a40038cf1000632c4662800117de28ec3358bdb00f6261c02c821906a6002c52381fd18c608ac098864b0b3a002418585a101460a2c0938323006a15340ea85811ba210cc2d58e0d01d609240288e4f1cbe005c078800903aa000c05185a9000e0c7c185800b0b56000451d866b01d60ed428e861301c616440088304802f0eac6bf860b02fa365438c401580e6020429b822c802301cc040400b81e216a40008a3b15da0c7c00480eb06160924129824d049e16ac161858503aa15340078a4300160ed43098143148e028c13c80f3005a0982005c0f10b52001c6788003196233140008bef147619ac5ed807b130e016410c8353049a093c129824901d616ac045800903aa15340078d7f0c6a290c21980151cbe0b0c2c28e4f04360c7c706830b11c219cc631822b0262182c00b80f10b5200240008a3b0cfa094c340824901d616ac0ea824d049e001c6788003196233145f7866b17b601ec4c3808b0a9a003c6bf88e118c608ac098860b1486016410c83530c6a10cc72f8e4f05b20b0c52281cf0bf607040f08d950e320044005822c802316a470680011476004200bca471ba2028c074810d0c9e31e413b8819002e0b5c15c83910d261d0c3a381ef020d004605c8da91b560dc444d80f503d5003e1c483aa801b03c4523847d000228ec1b282990459002600488851489002e2d48001147603ac46688c905e2085c0b240098b52000451f8a3b148600244a385ab002d00260048a3d148e023407880eb000616ac04e40098b5603c40008a3b148616a451f86051afe31dc662800319622fbc38385f5000e33c402c8291139a261c02e8e0d01d6002c0068253036e06c42fd8077148e3744309895117b605044eb82af001e318c01e80090106214404c80f10b52000451d80eb0c26254452387530006028c18582490422096c354827b002200dc0784011860a01cc04084cf0f8a1174116400d81e2000451d8a430b5203ac12482d9097600340e485310a0a050c3098a4700320374067400d800228ec51f8a430b5203ac12482c3001a22bc00b400d800228ec075824900a2) (ReplayFast.packedGroup 4 0x5ab0b52000c0788001000e1f6451d8009148e06b4002824712da029a001c00101e2001c3ec8a3b12da000407880070fb22fbc383800101e2002452380070fb228ec00281431b02290c0208cf1000632c45f7805905221d3c4c386351b9e07dc07381ad12661a041008e0d037a214400582110131002e07880010012291c00387d9147600140a18cf1000632c45f7805905221d3c4c38dcf03ee06f46c08a43008218d40738e0d10a20024523809905d5002607880010006028c123830b05160a5400080f1000e0c2c00282470fb2259451d831f01c20822002c0eb000a152c522400581e20ed40048a43000a000407880071bca00246bf8a43006e002c2da82871b2a33c40018cb1048e09643ec8bef0616097463b821d0e9e261c478806912ca29140068dcf00be13944db81bd05620ada002c2270009003600080f10006091c18580a305160a52005c0f10002000c123830b12ca291c051828b052900160788001048e0c2c00184bd000a1f3a004ca4511090006078859d0b4200045218a45074a002417a85ab03aa03ac001830b049214bc42c84bb095e086c17880970b0a0a2c14182d1097e0ce2000c5a9000228ec00585ab0405002e07885a90616002c2d58001147619f40758249001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x440088040000080000000000000080008a0004000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x440088040000080000000000000080008a0004000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440088040000080000000000000080008a0004000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 101, 103, 107, 123, 183, 206, 215, 219, 230, 234] 0x440088040000080000000000000080008a0004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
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
