import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1d22a452889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xdb5af24a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xbd5732e4)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c460881)) (.fork (leaf 0x1622bc48831) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xf45e1258)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe65c5388)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de33c5786f)) (.fork (leaf 0x15629c51883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce19431823) (leaf 0x121812)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba1540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x101dfc260)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x16224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1da2b45282d) (leaf 0x144681286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe0dba24c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc4d82302)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0xfbdf03de)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb4561234)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1161fb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xecdd2254)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x123896)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x107607262)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4888f) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2ec5583b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2b45582b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdd5b3364)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be2844f897) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc157b2f4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x5b036)) (.fork (leaf 0x1e22c456831) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf85e925a)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1ee3cc738e3)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2bc5388f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1298a2)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122894)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14227c1081f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x103e003fe)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea394718c5)) (.fork (leaf 0x340580a012223846010) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622bc5388f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe3dc024e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f891) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10115f) (leaf 0xc8589310)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x12222408809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xff5f725e)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722844c889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb8569236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14785e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xf05d9256)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc53827) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd219422825) (leaf 0x124898)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a839) (leaf 0x150870))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x109e0c416)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 14 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 18 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1f22e45a839) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142854))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23a473869)) (.fork (leaf 0x11519b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbf57723a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x87)) (.fork (leaf 0x1822c456891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x12d82a)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x111195) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe75c738c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xce595242)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe3fa)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 23 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe2dbe24e)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc6d8623e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11620c05803)) (.fork (leaf 0x1e62d459893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12f82e)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b22644b889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6565234)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xee5d53a8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xd5da4246)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x15224444809) (leaf 0x108e0a264)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xdf5b736c)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f23c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x73066)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21d439865) (leaf 0xfadee25c)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb255d2b8)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xeadce252)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd1d9c336)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 9 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239462865)) (.fork (leaf 0x16625c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1be35c678c7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1de2c45788f) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x128820)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f821) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xca58d240)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1005f925e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc54831) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf25dd256)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd95ab248)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b899) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10ae0e41a)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 11 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x116a2b)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a899) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11d80a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x85)) (.fork (leaf 0x1822c4568a9) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xf55e3258)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1de2fc578ab) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe6dc638a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcd593242)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1025fd3f8)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce38c51863)) (.fork (leaf 0x14224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12789e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11f88e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xfcdf225c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1422644b889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb5563234)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xeddd4254)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd4da2246)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x132834)) (leaf 0x3b83f0700dd1b43504e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x101147) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xdedb624c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x6a054)) (.fork (leaf 0x16e2d4598a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf95eb25a)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1378be))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb155b2b4)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe9dcc252)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd159b244)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x1318b2)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 9 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca38c62865)) (.fork (leaf 0x13625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba354668c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2c45788f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe45c124e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c48821) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x120890)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec598a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xffdf825e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb956b236)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822c4578a9) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf15db256)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xd85a9248)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x13623445883) (leaf 0x10a60d418)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x102145) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4d81f) (leaf 0x126645488))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xc05792f0)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x4f01e)) (.fork (leaf 0x1e22c456891) (leaf 0x149862))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf75e725a)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c718a7)) (.fork (leaf 0x16e2644b893) (leaf 0x118629450))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1d239c728e3)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe7dc838e)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcf597242)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x104a07) (leaf 0x1035ff3fc)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da394718a5)) (.fork (leaf 0x1a228448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1f62ec5583b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe35bf24e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844f899) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc758730c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x14620c11803)) (.fork (leaf 0x1762dc59893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xfedf625e)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b806)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c4578ad) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12b826)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e638c59873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd65a5348)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a899) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10960b414)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 10 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622b45588d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe05b924c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d239454869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc3d802fe)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d4598a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef3dc)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12a824)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b452825) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd2d9e33a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14e86c))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x106605262)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de2c45782f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe5dc4250)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1121a1) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcb58f240)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x130830)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844))) (.fork (.fork (leaf 0x102159) (leaf 0xbc5712e0)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f478881)) (.fork (leaf 0x1822c457831) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12c8a8)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622a452889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12581a)) (leaf 0x1de33c658c7))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45a899) (leaf 0x1518f2))) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1338b6)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f44087d)) (.fork (leaf 0x1722d454839) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722c454889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdbdb024a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23a473869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbdd742e6)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x5)) (.fork (leaf 0x1e22c457831) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0xf4de2258)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x112a23)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe6dc6250)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c629c51883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x121892)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2d452895) (leaf 0x14c868))) (.fork (.fork (leaf 0x108177) (leaf 0x1025fd260)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1762cc5583b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12781e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11f80e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x640a813024043084)) (.fork (leaf 0x1762d459833) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xfc5f13e0)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de39c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xed5d3254)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x140850))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd45a1246)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x10760740c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12689c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b846))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11e80c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x5d03a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf8dea25a)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13783e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xe95cb252)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd0d9a244)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda19416825)) (.fork (leaf 0x1722dc4b837) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x131832)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 16 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x12e25449883) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1de2c4578a7) (leaf 0x144858))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe3dc037e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f891) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10c15f) (leaf 0x120810)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xff5f73ec)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb8d6a236)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1622bc56831) (leaf 0x1478de))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf0dda256)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xd7da8248)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10a60d264)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 14 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 18 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 11 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2f45d89b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x126645274))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbfd782ee)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x4e01c)) (.fork (leaf 0x1822c456831) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x12d8aa)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c718c7)) (.fork (leaf 0x13e2644b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1f63cc6d8d3)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe7dc8250)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xced96242)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102a03) (leaf 0x1035ff260)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d239471865)) (.fork (leaf 0x16228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe2dbe37a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f899) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc758723e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc598a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xfe5f525e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6d66234)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622bc568a9) (leaf 0x150699530))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xeedd63aa)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xd5da4346)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xde19c27847)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x19224444809) (leaf 0x10960b264)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 17 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da394568a5)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc5582b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xdfdb824c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc357f2fc)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x79072)) (.fork (leaf 0x16e2d459833) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xfb5ef25c)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xea15429815) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xeb5cf252)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd259d338)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x105e04406)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 9 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea39462865)) (.fork (leaf 0x1a626c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de39c678c7)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc4782f) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1288a0)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de39c678af)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcad8e240)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba1340e80d)) (.fork (leaf 0x1ea2d459895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1005f93f0)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xbbd702de)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12c828)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xd9dac248)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xde1ac33863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x151872))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x133836)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 22 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3345688d)) (.fork (leaf 0x1722d44c839) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11d88a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0xf5de4258)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e4748d9)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe75c7250)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xcdd94242)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x102dfe260)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394718c5)) (.fork (leaf 0x16224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683286))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe25bd24e)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da394668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc658523e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2cc51833) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xf21d432855) (leaf 0xfcdf23e2)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5d64234)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023f47d8bd)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xee5d5254)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd55a3246)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14f86e))) (.fork (.fork (leaf 0x13224444809) (leaf 0x1328b4)) (leaf 0x1151dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x107147) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xdf5b724c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1be27c4d897) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc2d7e23c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x72064)) (.fork (leaf 0x16e2d459893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12e82c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de39c71867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xea5cd252)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd1d9c244)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x105603262)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 16 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 9 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3a472865)) (.fork (leaf 0x13625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1da394668c5)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1de2fc588af) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe45c1380)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f821) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc9d8c240)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec59893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xffdf83ee)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb9d6c236)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10416f) (leaf 0xf1ddc256)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xd8daa248)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x13623c45883) (leaf 0x10ae0e264)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 11 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xdd5b324a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5a034)) (.fork (leaf 0x1622b448831) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf7de825a)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x129822)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x122814)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e00260)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da39471865)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe35bf37c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4c821) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc7d8830e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xfedf63ea)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644a889) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb7d68236)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1622bc56891) (leaf 0x150e9a532))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12b8a6)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x124818)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19226444809) (leaf 0x109e0c264)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 14 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x14224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1622b45282d) (leaf 0x143856))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe05b9370)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc4581300)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x610a212422843084)) (.fork (leaf 0x1762d459893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfbdf025c)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11a804)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12a8a4)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x123816)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x106e06262)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1de2bc558a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xe65c5250)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcbd9031e)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2e45a895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1308b0)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbcd722e2)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023e478881)) (.fork (leaf 0x1e22c457891) (leaf 0x148860))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xf3de0258)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1722a452889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12589a)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a839) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a744cb43b98a4e04ec29243b1828204f429143a78b3a131a1c0c93d07010e9628686510ada15921c5c56d0ae2269a1c4cdc3066237121c3c70b141a1c221c2c6ef147e1bb21c1ce1703aa38621c0c4ef0bb50dfe38988a30de10df64c9817906890dee2ae8a250abd0de63888713134d044608881ae86ef1494512852286eb1aa43804309861227a418543478e0628fc38041c5838a264a0afc15f13290d160e08992867707541e4405d80ba11844c84335835e0bbc3518708860b014c22289948073265c182830d00720cb40d44327880e15bc296415d8f1605743c84321821a0c72189c5850b120ada188c4eb0ab90c0e3c98a3d0f210bfe4ca87e1123625b436d876714861da217dc5fb05dd0bce324864b134d0bc63828a3b0e110bbe38a870f035d0bae4c98181026e0702174c14d034a209440c899b132e0e841c742e7880e1c5437942df859e0b761db838c85a30eec4a08990856f1e6c15b42bf8fb61f544d342b98492092c0d0415f82be1db415bc79f035d013e02785c6856b0edc1dc85e08563034406981a8852f24841c942938e561cbc0d2415f932a1da40af876c847b090411e81a0850b0134053428389d213ac4c883b7133109161238245034109fe71b8e468417082c63d427d841631e213dc20b18ed09be1058c7484db082c63940b5816a2e1a135c0b5170909a605a8b8284c702d45c0425f816a2dfa0f0c1e116f109760f08b7684b707845ba425983c22dca12bc1e116e107ae0f58b5a84ab07ac5ac425183d62d5a127c1eb16a908e60f58b52846f085457c422b842a2bda114c21515e9089610a8af28447080c56b420d841a2b1a110c20d1589083e1078ab88433083c55b41ff955208640ff8a9a843f086454b421d8ace28342b2421b89ca159210bc56b09aa14aa108c0c91319082e637800118e1081e5ae84dd16bd08063df829f052100764c680c5003a032a0fcc04d008d07ae5a781b916a107865b68b6f021f13c42798991021e26620efcb5d13aa2d7a05fcb890a222e2a05acb7b037a2df2036cb23016a2c92005c00b166a2c8c59280bf0016084c10a8b3500da2ba457c8b0b00162cdc5898b1c817f2bf44e78afe80db2c945918adf138a2b82005c21b00da085457d821315da084456e820d159a02fc0f081eb03f208040ef800b1c8a390c52e400b801629aa0efc1df14f108061038a8283f3080454841eb83f22a820f0c1e1156102fe1058abe80db08541098203041a083c5878b1115fa2bfc57c8ae915d62b7c5708ad9158e2ae405f81ff03d62a6454d8a95151201b454340bf95522a8c55280bf042d086e5898b208433086454281b1150d08660f58a88842f12544c6421595de06ec57842138406084456d42038426085410181ff03d62aac5568aa515322a6c54a8a8900d62a1a10ac20f1575084e1068ac884230844107820b157908461068aca841f2acc0018ab4841b2b040d98ac2841707841018aae83c307e40f08a9e83f308040fc8a8e8403081c1008a80840f081c1058e431c82296a105c00b14d1081e0ef8a76840707840ff8a9c83c307e40f08a8c83f308040fc8a7e840308041018e411c7e2962101c00b14cd08060ef8a7483ff07840f58a8a83c307e40f08a7c83f307e40ff8e3f1c7a295a0ffc00b14c907e60ef8a7283d7078453d81eb03f238ec71c8a5283f3002c53041eb83be29ba0f0c1e103d638f471d8a5483d7002c53141e194e2077e4c38a6c8017260c52f40098012281400541dd8012280c00541d58012280400541d3801227fc00541cf801227dc00540078012279c0054005800a26dc00341bd800a26d400341bb800a26cc0034003800a26c40034001800226bc00141b9800226b400141b3800226ac00141b1800226a400141af931226144d141a9930e260c4d041a5930a26244cf41a19306261c4ce419d801625ec004419992ea002a0cac9730015064e4b8800a831f25bc005418d92ca002a0c5c963001506264a5800a830f2514005416f9186002a0b5c80f001505a6360800682cf1af4003415f8d72001a0aec6b7000d053e35a8006829b1a14001414b8d06000a0a4c67f0005051e33b800a828b141c00341438a0a001a0a0c503000d04fe2808006827b13fc003413b89fa001a097c4fb000d04ae27c8006823313dc003411789ea001a08ac4c30005044e23a8006822311cc003410588e2001a081c46f000d03f6236800681f311ac00340f788d2001a076c467000d03ae232800681d3118c00340e58872000a06fc4370005037621a800281b710cc00140c3885e001a060c42d000d02f62158006816310a400340a5884e001a050c425000d024e2118006812310840034085883e001a03ac41d000d01ce1fd800280e30fe4001406f87ee000a036c3f5000501ae1f9800280d3001c1f8800480cf001c1f7800480cb001c1f6800480c7001c1f5800480af001c1f480048097001c1f38004808b000c1ef80008087000c1ed800080830f4c004403d878a002201dc2b7001100e608a8004806f0444002403580d60012019c065000900c60318004805f00ec002402b80720012013c0370009008601a8004803f00cc002401d8062001200dc02f00090066002801f000d005e002801d000d00560028017000d004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x16ec156842c8b771eec14842c183720b0407a80ee8b7306cc03b805b008d0f8e4cd83a107c503ee4cb832f01f506160bc818485bf0b7c4cd41c79326070c4ed81c68b6f263c2e78a0f0b990e4e1c9899a872b0e544cd40c981920332184c309132d16d61c9899a871b0e344cd45b3872a266a18ec31d133116c62f189908b5f177c4c845a98b96263a2d3c5c9131d16962e7898e8b4317844c845998bba26422c8c0070cf1099e13389948b1f000434341d383a623222c6c841132d162e434899883ab07544a64589800a1b0a2c2c8671331160e4378998879f07741e740ab8156262a23bc1bb08ed15f63b789948af71dac4ca405f80ba261c02f45738eda2652218c0030861073e0e788128ab306e40774509837a14222a7c1b3008d02be057898a814f029c4c540a98152262a056c0ad13150c361868996860f0c1c4cb430b8616265a18fc31f13310c96192899886470c8c4cc403f800600fa263c1b9098d067e0cf89908347068c4c8454d9086265a2a3c845132d15160ee896c801300244bb45398c72264a29bc5c7131d14ce41e8996818f031c4c640c5818a26321c7c38f1335140e0e38992839307244c944a5894a263221ec1b30879127e24f898c894f129c4c644a1894226321ecc63b13250ce631a8992866718c44c9425180120f62114c33306722692107c997114e10ec214407f84a201fc5a18b4516762ce4589898b01b22c8c5948b17041e2bf40458afe80ff08a4591850313162c4c58b820f15fa01fc57f452183d2072a1fecd3307fa34d228fc22d04620682283cbbd0ae62efa163c2c70341032e065898c87ff06c4364841707fd086e2b5821a897712ec553422984522cb21d1c3a31c1914161d18e0a8a0708a459744a389462b4a24bc49715c514064c7844309ff263c2f685ca89fb265414f86990ee108ee671823b19c913ee60885f1182513e61af837105760d5227bc98f0bd613542e744f5931e26442f585cf022e178a279cd330f4234d2278c58102e606bc270c0050351134662a81ed18a5133660f8c211822304c60289e517f9132e671871719c913262ed899086e322f41b88998898b043419244c386de12f2260c4430fc612fe177848d035d12f64f6835485bb1e743cc89a684eb1cc4115c2dd1335088e4c580af137602aa0fac4050ddd07b6331899303da07d44c8866b131908564c981d10385084e0c181810341080e22e849e83d713bc2ae41e184ea1e844ca41df83620ffa05ac98f0b9e28742e540b389a6171a04dc99109ce17ac2ef406d8e6e1ccc0d2400b83be12f405a81e1041a2dac0f5822b0446002c1018213042a2d2c59c8b4d15fa2c4c0368afd16722b3c04d898a80db2b5c575806d15fe2bf459d8b3915be2b84059848b131901b657c8ae715ee2c3458e806d1661088e1118b0716262c6a115cb1304562c74599800b169912f605f8b9483bf2e9c5d284bd03be2e5a25ec20d16ce09741358255817e2e4a106c255097a08a4599820d04562c7a25ecb4904522cb45918b25168e2cec4e88b38845308345898b1a841f07fc581420d83fe088c58441ff845212f425f820d041e12ec0ff44bf89462b5225ec49715c912ee551841b154912e6630800718c512de6508005194512ce3658cae896312c44c68d71055a35ca258cd71100235ca256c4ad132e377c4548ddc895b37741b08dde8747266c70483a31c0d12ae71381dd1c5108de71780091c6108ae1118b0d046e125c1098ae8844708ac25584a3044512ae24b8ae689472b3c4c78ad1060a262a24ecc930d6232520cdc19b1321126e26d85c68933264427786590bc5125e56f805d15c1124e66e8cf119e6338c6728cd713e6333a248c1bb0351123634986f688eb1f843ef89a688e70e8c1ca44718bda17ac177446f8b9a263a236c4db0b990d0e6e183431b8911ae087805d0bb2066a234c991131a114425081050bc10cde6e183371b8904ee4c780c3035e04ec0a085c888cf158422f80c3035d119622585fd06f1118e3b3899488c317144c7445f8aba04642b0444b8c02181417744498cce13a42ae43a3874610ec4cb43918722266a223c1170276157a21dc91f131d10e635787948383264c0ba813703d2070221bc10b033510d603e898c88670cb419781a885b30b6c16c81a0885f0d641b189a4885b20044c640eb931a128c075849e88571da44ca4429907e265a213cdc310fa3712212c7b50f7206ba211c57b134d03ee07d8308884327c41aa441f8fd21fd44d3441d8b1a16244d3440d8d9a0692200c5f70be6269a1fec7af0f5206ba1fdc5f9134d0fe643f8885134d0fde5e18bd887eb11442f043f38f2a28443c740cd819a26321f8c9930a1a18ea1f7c77113290fb635788bb068d0f0615e83c087d71e54509879282931aa40a487928387070c4c94349869226921f4cdf103a637ca1f3c9e10385033e4c681e9019d0f964c981e706f90f8e161839487c3370c6e2888b111a06ba1efc98d03ee033a1eec0cf13190f6e0d786930ee10f5e3f9830287ab0af44cb40c9931a270c064405d80ba117c4c643d39a0e346a1e8cd7f039e36021e2ce1307890f36167838c879727d41c943c98bca26421e3c2c3071d0e0e1c18e1c878b0e0c70d43c390ee21d44d343c187420e521dec86d133106164c881850782263a104c20907790f062f585e4877b)) (q (ReplayFast.packedGroup 6 0x266c4c980890e360e3c1d5815f0e46071c0eb84d50b6e04c42f583e513211c8e4cd838d05a226544c980890dda08ac4cc84e511761abc2c58145028604fc2af84190b6e26340eb81e90a051c360bc8991132a1c8c0bc870d13211c8e376815f056e283c2be8693035e1c862f684550b411bfe4c687fd0dfd1c7615b81af0d461e5238dc99b1326060c0c086828e1b25045098473030a057a37fc98d08ba106424f46fd81120a641484547885204fc2a346fb93260d144ec85028187101c37880c30a4d0a0e1418551034a1be620181de8ddb264427185eb0b611bae0a2812f0b610f6e115899881631bbc05886f682bf26540af82b708860f6a210c12706be1082374c99102ba16842f581ae830b05e40c289908dcf26443c885a10bd60ada0c2c4e303090eae49083ab132903f629b80fd08dd1ade4cb869d0d6d1a86350899087e3190c1f840878106021c0d046e5817a148a371c1a50d86077a36dc17f02fa1a0a36ac4d9113a14ca31ec4e70b6117de286863c830f061c4d345f385de17dc2f946c38a32145c0d246c182460682233c7010e0a053c23346bf8a2a144c0d246bd880a077a35dc1090ab119fe4ca8441123a265434c867e8d7306bc17786a50e151ade4cb85470a9a1a5426c81ae8d6b205c40c81a48d6704c4321851107b11a8622885ed0792288c2d0469f8742266a34ec87910f606ba029c05313150b1616282c687830f044cd468b871a1a260bf817d0341041e08385588d0f0e841cb443b83ce074408e81ca875710ec1d589968d0b11e421e42a5854a1f8c4ca4683846608d40d045f386f217cc17746818d52163a33fc9950fb210aa33ec9930a1a190c29c467b931602bc4e080a88cf3014405546779b4236d213dcd931ac609ea2efcd391a9917766878d288bb7343c69145d999d233fa12dc25b19a512e665f8cd2896712e425945d7982e30b22eacc171865173e1578c008b8b2fac60045c397d6301a12fc25f17b102fe05f8bb28b832e6c5d945bf817e2eb22decb9b175915e627885df1a9d13c626f85dd1a75137e25685db1a4912b625685d91a2112b624e85d71a01127613685d519d509b612d85cf19a9096e24e822504b609b4642449d893a3302112c4ab044a171462244ab8912170c617448987d2170460c43e9855e16fc60142af855e16f45f642af84be137c5ed425f84ae097c5e24257817e095c5d741f98366004412281f8817f08e405f8b9c81031ffc1574047836602040268177008d0e9e2bc817109e1087e28b8819037213ac26983a683bb192c0ee87e1115a246c4b641fd900a1222030c1fd00c107fe0ff8b29043e12b45a0423983fe08e42558b2a87470fa41d145e38bc60e8a2fcc3e90bf119d62f185f88ce737046e846719b7e3742337cdc11b9d19b66df8dce8cd7366c6d746659b3636b2331cd590bc1195e6988d468cab34bc6a3463b9a62351231ccd2f1a8918de6838d1c8c6b337c67a463399c233d2318cce119ed186e1378cca8b9b1734665420b9872082a307cc3b0415172661d85c88c17303c6114609981a308a302cc0f184917fe5f08bf684d72f8c5fc400b80162f4212ec00b179d07fe12e81ff160909765808b18846f387c11b42559c3e389203fc07f176d088603f8bb4801701fc0058bba841b08845cf407f8bfe0954135825d00fe08345b445ff84422e8a2fec221174108de7118236870738541c143a39c0a0e8a2fcce030745141670085048bcb37fc28243e99bb60fa22f1cdd907d112ee6eb84ba8947375425145e19ada125a258cd6904f90f466b383d1096235e21e8c3d11b0d177e69b85dd9a42176e68685d999fa175e67385d599a2173e24e8cbc84df323c13745cd992209ba134cc8d04d1172e645826884c7322413144b7990e098a259cc8304b5127613684b3096e320424e8c96896f12dc65244b3896632c2105cc4f04151726628820a84b3313412c45c798960962127cc49049d1346623824e8973310c112426d8b8a09b425c8c4109a2315a25cc4b918c9171661585c3982a17065ff85bf97d216f65eb84df9782097e5d58257817e2e6211ccb3f043d02fe25680bf04be095c5b08b3d047102fe05f8b8c895b2c9c255cb011629086654a821884ff2a4c10c423784fe08dc2558e2c846f08dc71a427f84fe12b42558e2a895b08dc71943e987d237bc2568de487d30fa46fc44bb897637b42568de289770fa46fb44a3894637ac2568de089470fa46fa4497892e12c46be449787a2362a13ec27d096235ea13ec3d11b1109ee13d84b11aed09ee1e88d8484df09bc13d849d193d09ee25b8cac84df12cc65c426984d209bc24e8c9c84df12dc6554269896632da131c26304d2127464d4269896e32a2131c4b31969096e12d8263093a3262131c4b7194d096e2598cb28417082c12d84d118bd096e25c8c6c84b309f412c84d118b9096625c8c6a849f09ec12784d118b5093e25c8c68844b09bc11284d118b1089625c8c6684430884134807f16ca096a110c0bf1721087e10f826304b2093c5b1421f817e2e3a10cc225092e128c1108219043e12ea16ac4df131d0b2616a89990592206c4cb45bb9bce0dc46f4448d8bd217b42f785eb035e11d424644238f3a1e6421182b685ff077417f43bb876e0eec21c899881df06e4096810701dd13f64c98127042910b614c84fc855b) (q (ReplayFast.packedGroup 6 0x17a40c54431835e12fc34983db940e1bd2141c419131909f626c887b0a6508064c885eb0c7907f60eb846d131d071e18280a68327263c0eb84d508dd038659d8b3901c2039c0d4413f827e11ba029c22f00a5062e2f789a6831334ac6a040498092153a0b5cd411aa9051e22d81a480a7089c1ed838d04fa014c4cd899301121c540a387ff03261ff451c86fd040226344ca895d12c207f420386f50de21a344578493082215bc383837106aa144409b85670d0606cc2228282828f09f438a899b07b60e34168838f00a6264c04481471326263c38681310f160f9435786b10992043c0e34147870e104435787051332063c45a822b12ba101c2b7899112c210c40fe81470e2a10442b783870d52117422d84450a7e1c9c2b341478f2216840b58189028e062c4d34493932607bc243c1310689062e0c5818d0de111164c98089090d0f6e4cd89930306060434142c7814201d4250427d845e264c044827d058e1ffc3fe86fd05222634222898f13360e3416886ed0e450b1e163827d132602244c7838d13360f6c39d849313360e3416889930dda15ac115899909ca0fb445d8565083214441be898c89270cd4506826a89171a8c3ca81670e1511164c980890e490dfe13482b70f210df60f4837c858f09f44c98089058e1ff44c681ef02620d12163c27d132602244c7899b0e1a0f6a13ec99b132606040c1868284d70bbc0d786a30e1509a650984550e39098e34a86f280a7089c029898e84b31494052852a849f229c1734053845e014a112ca190a4d014e34f838f07560e3402986d9132602246c68d490e2a0dfc02e82250ffe28e43bd86fd052226541528573088a08d42a78683080e104409b86f10e0e230445788a706aa265c11982c6844b1c542658ccf13360b447088cbb1a3e37f457e8bd519f630a46e985bb09fa2e5c1038407041a086403f800b0e1a2ea420883870e7e141c2b78bb105e210c43bf89971b3e2f2c5e389991b66122c69a83bb07422f7c5ee8389131a2c94589899117f634245f2826b17e62fbc06c84fb1812301459c8609183e306c2558c351862093c2e4825904d209f4112826284fb17346638cc30c6a124c66b83d31a0a33b431c8d171a0634ac6898d411a4e355469e827d1ab235bc24b427d9aa219943a58d6b04f90dfe02987150d3e0e3c1d5899b071a0b444c980890eae1ffc3f687fb14721bf4148878f132a0a943ce840703ba0dfc37a841d134e1d6c32485a9028e104421847578e2a266c1c682d1071e1e2c3c886af133208ac4c885a10bde17a420384110e7e15bc3828997086222fc45a83a102d6269c0ee89948e9719b46cc84951b521d266dd8dca8e1b264c09883e5068a26440f7845d1319071e27e84071332264c0e3836f0262075c191834506aa07bc45782e5131a265c20784db0dca128234fc99b1326060c0c0868283c307840d444958cea12ec1c185e504aa0f1411b432986522692029c6d91336264c044822f0e1a1bf414c87ff00a6264c4cd818103061a0a029c38d071e0f6c1d5869f0e76265c029805d13260224115804713321a0c0e0898d092a0fb2029c9910e921364029474985de06bc35183868e8f1a8c1c3474582f226443768a1303091d0e0b485328e5b17b40d7470d845e1c32391c38f0756266c1c682d1132a0adc0af82a5146a0ab42bd83db01d21c72386c99b1326022439187ff0ffa0a444c682a50e1a0e341c782d10756057c39286ec8e47264c4ca899b01120774391818103061a0a391c38d07b60b4402e873b0e3a1bb42b5822b077626643bf879d07da139445d838708361064004858b06f2263406781450e451c960f481c10a061a0c05185b88e47192406c85908dcf27bc14846d99326022436c8723071e1d0c36c87231336264c044872502620f941a2899103de26343fe845d0dcd1c9636c822f0e2a1c8c1c6899b1326022420887250ffe28e41488707054a2304203856f0de21bd4457868d06aa04dc28886830ace06cc141472588221c541c6899b070e0fb438286a9133222fc45a822b132207742b7872508b614fc3964743932a1a7c4cb873f932613f420388a709b615bc29483770a22075c0e1472d843a1c9e285850f03491c9616882b50f2217a416e47239336264c0c181810d051c6e5f78c048df31bc451a86f28a7f1c5420884e90e0a069429f86f88dd3110421e46e7931a103c24f46d99336264c04486e70dfa0a643ff89ef0dd21b644c9899b0302060c34146d9871a0e3c1ed873b07561a7c4cb871b09b2014c4c8822b077626643bf869d114e1b64299471b85de06bc35183868dcf266c4c98089132a1c6c15282ad0e4a0e3416886e713361c6c4c98089054a1c941c783ab071a0ab44ca83bb0eae0adc39181c703ae1c9a373c9910dce115438e87230bd6071c2d881d70e591b6636c83868dd327bc3ff82991326266c04486e91326266c0c081830d051ba61c6838f07561a7c4cb83db00ba1cec37484d900a62644115804713321a0c0e0898d0e6710641f64053932611742f5898d08de169c0eb80530e66140a39dc0f708aa0eec4c846e985de06bc34a88a70ded0f6e4cd838d05a21e2c37486af07b504464c6845d0f22057408884a48dd3264437487398bda168239ac4430ee51cce05d80aa8e5b045c2db472789aa14da392c9930302060c341471b932a) (ReplayFast.packedGroup 6 0x26641db84c483f300340fc433d880a0d2219bcdc31b8a0cdc19e4331869a0cc20e4c1c913251aee16986ba8ae715cc4ca444d8b2e10fc226843c90a716742678513098d17062fe85c08cf319e44c5484b931a0164065481b8b2e206a424c1ed03d21ede3db8990908b1ffc3fe87ef131a025414848438ffa2632420c4cf0a6d20fe6aa84b0907b07b41a2483989d220e204cc099034120ee4c58089015520e626984c68ac715bc2b14395927a0e544cc42cb85960b340d04461931e118429b47b3931e193426d84610f650e564a08395057a266a40dc4411035022e045898a819b263406589bd019920d62b386649067109c4cc427984f213cc4ca482f9a7a20a63fc8d5107a11de62b78778904f16b42d581a484f334cc13c8d3482d734ac0b584b0904b0e241f089988e2f338c38b8ce49047338c4f98ce48bbf177c13d48219326143432c8538881b1b3c206481f931a1fdc24f43ab8b42287c2d741258756263a090c121024a068239fc73f131511865158460903b26445fd84fb0473301460d411193162c4c11c4085932202143ab811087030e044c847418e7a1d040d2481b8e82116c21e44cd984213345fd8c04839307244e48344867b0cf44d243498a1e0ffa1a1cdc31b8a0d0c1a448079822180c609407980ee01e40d0433186620d2c4cc81a91116201a40ac69b1b51151632288a50a89204e4cc836f063920464cc836f06490cfe19f887d1331203e24284830349031e06289c7018d203602e878a8d7704b435d42d5932e0b54299480b8cb61322182c305131520263d880030351201e00181ae900b1ab42c741a38fde0fb20cfc9910346270c0cf480381fa1ec221cc7ef08711f46366858e8b37166c4c9477783da16c235ec50d0a55166e32c867c8203040409185588067084401980c482f7132c67641678dee02c40b381ae82e7166c0bd8990806b029c01a80a882e32ef45df817102e606a206bc0d501ae26921e3c99b07420f1a11cc1ff04721c84591451588fa1454331c4150d79083e4cb868f041d16ee45a87130e39125624a85bb0eed12564cb85bb1b7a19cc3e884948b9b16ec2e645e38b7612522e4c5bb0bc5159e2b3866284f717242b3827a894716ec25143d18ace0f422fec2070bf912ce19584b2896f0cac25b4489840e08642448c328b970cac2e5461b8656186a110c20704410836103820c817f086410380be80ff081c03f44ad84320cac10384ad1a4509b6103832b043209b212dc219040e0cac12d45cf840e08642e743e9840e08641f444df84320cac10384de893b0864103832b093a33fa2dfc219040e16fa400c219040e1224616425f840e086412f4257840e086412b4239840e086411c41ff840e08640ff42af840e08641578c068bff002c2ff46758b7619d21d1c5bb074517e62dd85f8897716ec25d466b8b9219aa332c5c90cc912c62b384b08bc3159c6ad85e08ff317246cb469b8b923662104c69b041226523fac10b0ab11fae09b813903411fa62668be517dd180e3038603035d1cfe05689b901551aae355873e8ae715ec51a85728fcf263403e80ca8fcb14b450d85268fb7106445d8700860b0c144c747d588aa1e3a3e9c9930262079c0e447d19b9637342138db31b6d1f2e6e187b11b891f164c981e900f6140a3dec219040e095c28383f68f771fbc3e947b98476335c65d8cc28f6f166451584c881070ab404186828f6b1b1436481a48b37166c4c7425d90fa0d044cc400b840e09743db8ba902da1ed400547b78442002a0b6c16d172d17266c682c91b1d081e103898e86570cac2e489948acf159c4c547b5841a01fa018c033006202aa3d9c1d704fe14da0a7c14f02ce1e4a3d8c89d113606ba36ac6d5132d1c8659d80d9167111ee23d847f03491296390899084cb25042d9426184c2099405540bd812202f42504085894a021424f47399322114439c47ab931e17ac26c846e8f531abc43947a791520d821bbc8a709b60dda1b0c361132d04f629b813d0b51157e095855e8f470e641cb426385de098c0d747a18ad6138c10e443185de10c23c4c2ef035e1a5437b43db87b61bda3c3c3710e091e0638a86d88eff0edc1cb404780b6011a10bc56b09aa085c503852c8efb1dcc082876c890f264c0f38486820b03b408284a08ef315ac0d7448b8f16122c3ca80f7035d1dde6de8673092a1dd66e58dcd071236c46db477381f203a42504771931e17b4221876c87530ea41e7476f9a4e34f23b6c98f0b4e28642d443f593220bbc23883f483ff2c4c0ff42f585ea0c9213fc4db131d086613f840904311dae6618cd68ed3370c44e8dc48ecf02ac01380a682db2ef40b68bbe8227044c4c84765856e0fcc18186a708a606ba3afcda51b6d11160f584ef088916065de8581177d1d765f38bee8eb72644271856502820f223acc99109c616c40a08564884b34cc2128d348eaf168409584c88e970fbc081842a8e7f1a342c7473b83c607cc194472582ea05dc0d04723906614da38ec70514721c1a386c40f0e091b6620388af0df11a7e26781a48c7b283419a4193931e17ac0c945cd933236cc1c4866d1b76372c24a45c998fa082463f45679aba0a946af432b98fa1a6c63f411388aa1e4408985a086530cac194453f8f2a03dc3c544ab8d32211a24bcc110c06304a236c4090151111604885648317)))) (q (q (ReplayFast.packedGroup 6 0x23ea4a0cced11fd23c64788dc4926f0fdc5f8450587ee17121e2c505078924d66628cd6926733b447f8d12877b1a741de4931986212da497c3f717e2301204bc09703951d263a485e291e30d2c1a681a891cf0adc13581af05de28e434985888bb319643d0456b9b8623c46e244d78ad6135c29441df90b6069420a81de83cb0794108444b82fa239a1dcc4d50c860ee42958405028223142db42fb88960bea275c4eb10a5131648d8915134d09b60d2825b88b2131211dc25b04da176411d8cba925b111434e44b989721762495c68d100924962ca859703490f5e02582b708a60f5a491c79f0ae5248634b8846818f031c4c6491f85620322465c99b047e232a24dc98f123a126a474cc1111d2304a004c6610011243e0b98344898f13a4263490d93260254249490b8d32118a3eac79f0fa9242649389a6839307b40e44907931e247426d8460920b02541be490385be266207fcba901fd02ce48e80b291db084c1c640ff8b7e03fa348c72906fd1a06348868081ff141c1fb40f181fe03c2475cc111835157e0a0855e8f470ebc3d1488984b61762441c8831112269a459c2ef116523963838a0b0e151c6638c81ae919f1abc46745b393360e641d685b2919f1ff422e893d0ff117962f283c4911b266c1cc83af0b6919ce0d286a9070d044646781108b9b23b4339449591da172c24a85cd1119081e47588e5119e081a13dc8eb119e239413d490191da12523dec8e5119e1ef234dc8ed0b99178e47685e28bb323ac2ec4489919e2394244463791d618da1e9c8eb07a502fe46780be895b23ac46788e50d3612b212dc8cf11ca096a2e7c8cf11ca173a1f4c8cf11ca0fa226fc8eb11ca233c34d84de8b7f233c2df4801919e2394400425f919e239412f41ff919e07fa1fbc8e507ed0abe47288cf055d17fe47285fe801723940058be117f10e0e4768382878b23b41e248ff91d6340a47ec8e517bd23ee4728bdc91f323ac68244658ffa105438042fb88ca0bec1bc48f7933616cc4f1838e91eb24fc3fc45839332139443d85828e5b17ac39648f381ea156224ec0ff0ab100f64cb899b073216cc01e830c84db239447588cf04da1764411849c91e309740dd87b08bab001c4d242fd8baa12da17cc2f905fa099a477c699118103c607885589047208c66748ed91da2664707893f1c2123b670783bf1c2123ae67c88eb19f21cc467d48eb932a090c67d44cd9816133209fc145027d23a62f881ad1321239e07a810691cb2f4c0b98bd48fd326445fe8c090fd1238e4cd83a1047e0e3a470c99b047e0f1a463c99b118e0e3246fc8151b75237636886d303490afe15f83ee91b707a459146c182521b022ebc5d70965236620b87068d4b1a9438348d7982206ac60948d5835a2f946098bef0471234e0f4812703a201ec0e54257919e2634592872104ad031602e80c491a30444467cafd01162bfa430cbf1180a224a0b9c17310c2264a466c4b119b5232e1d082c3078e278c2d947d18e7a1f42464c29900fa0a42463c9f9072123162ce859f0349230e1618420918326543ec83ee917b264c0b9838e8b070ef451e858289e304b409982b887a304a409182b88073265c0d4820500710cae4c580d300490b0625b8c1b1861086608582c0840f1a6c1e88207065608642788d52896f1a6c25b427b8d3609ea259c69b0965171e34d85c68c1f1a6c307420b8d36082a136c69b04d9096e34d825a893b1a6c24e48b7932e0e8415e830c8f0f0db43c346739b6226642e58dbb092a19cc6d285e31b3e109c6e5439f873e0f3a012c98b004a19ea459c2f108221ae23aecc1f099a13ec3ae4777838a0f9c3bb48af85de12fc20386f884bb0cfc12e81a88ac710442b146038c06263a3e9c4e50aea1592243c9930fa62724243475b93221d6c50987589153264432c8827034a13a41e4489d8d461e6c1f54497892e263a44cc4190cbe117a38fcce30e3e3392449cc1d17ca1712446cd9d1b49202612e88088dff1bfc333898c90fb1b4c20b87008b0b26642c28a4d0b150fc62c989930cb2166c50b83f090ef199c27785e68663370c6e2888d066121d62968647940e14aa26ec4dd131d19063208647134d1586208856f0ac1202619f880890e3116424f486f8ad614a2436c63f0ca214e2435c4d50bd615ac284469b987e193461e407f8d3601fc4348bb080ff01fc5e54869977a2efc4ef8ba88663370c1988dc490cf265c26d88658d32168e2998a4d0851163625784b5035d0a164c581a1010e0a121e6c5930b4626444cd83b7047e0f32190c999076e0c8203cc07903f115364cb858d146e1532430c5a3131d216e23c847d03491fe63c58a430f191f1609881ca87cf264c1f381c486fb0df44c9460b8832182a2d0c1ed03ce16823a2c56b09ae14aa305c66703d5181630586051822304c6048bfd13ca2fea335c2d9071906560bc87c4830f06540c34665923a263a2b3c5670cd517862f0866a89a3178433244b789a212da110c22117951a6e03f8bcc8cd71a6c33545cb8d3636aa2bcc3d11a72354a13dc27b06560864103857884df172c195826f19991b162e58cc88963172c66343d187a21fe204ccd570961025e04b8098877f25041df89908c9b19344c746ab82e61d12080c0f1020109fe36286aa83af07440eb827f0a491a161f88992898b167c22086848693) (q (ReplayFast.packedGroup 6 0x2756026897693a7372c6dd8815107e26e634b8d42915726e44c7436191560d824e8c12511ed1eb61b3836b01ad1e963d287ad134d273e168838c900b1a3c40246e781121b9a4e6c4f31a1527264cc88bb0b09271e3f783ea8a6f0c1429b40b7901a0f7203cc41b0e010146028873e80ab013403c80b70e7d012602a8048938b013439f49c39322196c3db49c18ca2198416e42bf85ba0afa1b2c2a306c923ae36388ae8ebb2fbc3f48c0b0eb921c64cc88bb11d5160646885fd1762250c5f882af0b02263a21ec50d042d04fe2cf843c81ef265c4c7813f10e103a607480f70ae5059e3f1829902cd26fe1b782cf06a926f63da868085fb0fa417e480197fa2002441c8831b8526ce4c68b250e4216fa2fac5f50be51cde15d836f06a9191e65d84b88c830e2c28687370c82191a39bc50d071626ca33fc9950e6e19fa14fc29f1315204e167881291eb1abc47a43a98d5e1ff4380436586ca0ea24ddc713116a1c1a18ec10f0d620c723f2c4070fc9219e43389968f77229c37746eb8d8e1eea172c99906920edc17285b482bb0574396425187a618e20fdc1fb04a105160a289710dd526e6220849a8a57190c26d852a936f1afc12c425588860952036c06d02cd23be39489110f3a23ba4dac56f0a5126ce320852c883b1e7420e43b98772263a3eac93d0fa9219e48e8866936311744c849af931e135429581410b6d26b626a896890cf265c4538866894f129c50a84a0902326640868810883b1e6415b8407083907d636781f493571ca439a481b8906206a359c4810d6521062ce88408afb057c15b857c8d67164c32d86b284db0a4c13649a38266268a2c3c58705b9066e4c881f7033526a66e984ba883b107429345998b3216bc518899080db291439b806d081a07d20cdc991076e04340cd423997de08e449842038cb6080a4d1c12d0341268635d82b890972634068884a933f306c2e3444b932224f42254965896225924cec64f0b61095e4c58b1304ad1dde4c981d1042a02240b987768f8b08d43e2498999e218da4c3c5d709f6263a37dc98f0b9e13ec2eb46ef8d321bba046c9930306023437d44b9999e132c25c481f852a0a9c148479193f60e322bfcbef1039114615b857f05b90a0e141881e879311441e441618f2228e43c740c582c2031446a498580ba03323edc21302391f1611987da851f08cc14782130f89260e0b9838c92eb0bbc4ba498182fa08624bfc12511ed248e4c886590b261bb2224c98d08321ff428b86ff0892216a438c4d90a651f6e4c982130429115e22b849e8e671ff43994491923a1d2a244c6af0ffa1f6a17ec2fd0922122228bc65f0a2e1b0c42d88708e97110c49141678e96059c1f7497d85de1ae420782f092f734f404c411d80f604724bcc6c519b525de0bf85b892eb1044383439f83b60e7a376c99109c617ac37647358f3e1cd24b9c2ef04d6104438e497194260f224b7c1b1057125b64ab86b492d7084c0e881ca92d3164c39685b6929718842db41eb8d8607ac0d245d182fa0b7a0f5c4170cb207aa12ac5930e5a174211bc255046d23ae4cc84ef129523762ca859711b905c60b888ea8ddb0f2450986ec8aef193406c826089c3207449843158aea15dc4d342b386320c541c6408193fa0e3a030c08100c20aca08ec1d1023a13824b3c1ff0b79259666d896399e2234a4b0cd1f0bb5257e15c822a92bb11ec37f40b3931e1674059494b933224f4357858491fb120c3dd48938fb223042beca0f0af91e4e0ec8328835b1e7c3c9417197fa26440d68171112523e66e188091b89183e26c850880f30044009807884df183c137420b841609ba30dc60f0c350e0e105861a84ab0e0c12a463791f218da47dc8f91a31234e47c8d168443088447e407f80fe23f22e3cc370b8d210e5e488fa8b1b01ec2c6471f8e3e266a364c7d90ffe1f8c148898b00fa210a335c66b13351a063958680859b05e44694195832a264a08dc2cd02350fc61f889928a2b1b2428a410185a6040201fc029007d12ce4a584b292b708fc46447bb8fb21eea0f2c98d01ae07944d247e7931a035c3f34957932216b422d8659070116360e8858c8fa719443e9460185ba1804276c88703a9112e276880a81c32cec59c844b01c11b9e11f82990dcd220e4418dc49017264422e880a816702cc4c746e988b61ba24aac2b7077517366fe85cc9003200425948f191e2370a4a8cc27126123564c8893d0cb22352165c24b0595002649c800885970ae4165811a90c3306c17e45818b0221822e6cd2d1a8220fc2f085cd129f20a469e86979a3e349a25bc2b70d3a1a5c0d74489891212da3a4c1430b15170e336874887ef0fdc2e1494d8fde21f21ebc06507ad252e5f288008d2f1a9c34b85889293264449e845d0cce235627787b68edf1dbc04c469b902a1a6a2c6c1210a4116062488c1a861b068439287f482e30fdc00288d502e10c1e4cb830d13a60c1a1e7c365073a0f3a270c1ef03950f3e14e81db079d124627d8bfc869b370c6e283e1069a0d2c248444b800a163208dc11b089506b65fe8c1b1126160440341ab9822304c40381ad0356138247fc5cb1b7507360e681ca8e3f0b2c471471999c6339438f87188b0316041fb417b82f623fa10ac993011208524a3ccd71281251661a85c684bb370c12e8dc4822304442de4943978e) (ReplayFast.packedGroup 6 0x2cc00c898b03a2076c01886e7090208b4118898d042601440e582a103e6078c39d8329116e03d412980490a3d00c609e8999059e265c1d080e706be02cc0dd80310c4e1874315812712221b2c3ad8973040a1ffc3fe895b131900364c5813d13320b3c0068179076e0d92006c13d13320b3c313861d13220a3c117813d13320b3c01886270c3a18ac09382d3132204f44cc82cf024e00341b884bd06aa00ec0c081830d0500ee3d3836306b21b2c0e8813d13320b3c3138615011618ac09381cb03e600ec18281f9053202b201dc98f011602d4238803b0dee1bcc15284090152035c1cd83ad0b690b4e4cb89110eb6081411a8166851f2634240847d08f211743738299046608fc11a86cb0426273c422841910161d5c23484e905de19ca102c13d13320b3c4cb83a101ce0d7c05981bb024e24443f786c712e507e606b839b075a16d201dc8310e45003601d800d001e1a0a01dc6cb0c3a00c4313862b0eb604f44cc82cf02ce120c24287ef0eb626444b984550076084c4c780010bda22a201dc75b12e6012c1b283390076263a0b3c6cb12b608cc11f87ff042625cc4e784a5131d04f601886270c3a18ac4c5899b027a266c4c580310c4e18743158481090612144c682cd13220e0422a81f9040a266c315861d0c4e00c44c58481131a0b3436388c302cd08161028996827b1b9c14c8233047e1b2c11a80fb11762114244899707222634166813d0d6a0a3a15fc7410dd50a3e4c8838108aa24f4277875b088a06bc34e86a710e5081649e84ef117624b43d4416793220e0422a816683f326441c084550d6a265c46186cb02cf1fbc45d875b12e504f60d989570e4a1632073c08b1316074411786cb065626340b3808b1316074401282990ece013418280e70656263400186270c2a1874365822f0d060b4c3fe8419094211742298991066a04f4477899a82cf12244cc4115933608fc07dc99b04260f1a01dc759094a09aa018c12700762664018835f0e6d03de14c8050816703ec10240318062266a02fc2350fb500c63138031132a017c4c88615132e263c48e8501024e00ec4cc898b044e05dc34c80f703a202cc04586cb05de059c3798409038e241a059c1f9131a11f401889951336093401d8999059e265c02f86270c2a049c4c7891d016606040c1868281670e3419c880b0526045405984d30ea605dc21441f99316266c08e818103061a0a018c0310f92266c121803b13320b3c0fc89cf0302060c34141f98486262c0f8808b00be2644313812703a21bf43658233046a1ffc10987db03962634405845d0832155438682be83e31b9c4c541778f4e26fa0bac99b04260202018c99b0062262c240898d03a207bc14740319316266c11f803b13320b3c02f89910116049c0e886e70dfa08cc11a87ff04261f6c0e5898d139e11740f8878b00621aa40d081b910b5017e02f817502ee1a0a030c35f0e6d017e045843b131500ee045899b007605e421d898a8077266c313808b132224f4495848108fa11e4405844b08ba069411787fd007624ac4cd899108fa11e4313844b045e1ff449e880b09ce043c0d2861d024e0b6c0c088f30ab2263c4cb84dd0d421ad43658681132a25f411f88510a9a0e3a01dc6ad0002262c0e8899109ce24f409386cb0d0608d40c187db039607c4018899505260eac3cb88550f3e22ca018c24b0306262c14c81f9009a1bf4018883b00be00ec030492b933624ac0c181810d0524fe38a82f09257263408e898a91fb0b6c15c454d824a1532162c1a1058a23ca386c7150e1923be11f89d0917b1ff41c340a78af60c1405340ad931602ac056840903ad178e6898d2d0cae20d433689d30bc522e64c681ed03ce26c424f4813905214964b08d3e8723105c1f64081933602041c84205932e06a4219820488271afc29243bf86de0b3c1aa4311883222ec18842b1932e0d7c07d405193160ac402881a886730efc49f8998865f0bbc178432d834a104c37142bf83de0ce2110c221177a01fc1068b9713ba2efa14dc32f0659059e14d816682c70afc4ca406d80da2652062c16301890b96172899a85fb0bf44c7457d8afa2652147c235051d201639788fc8b030aa43ff86af068d097e12f85808faf015c4ba45178a2e26322fac969131d0c1e3f78306833b06742fa474b90262662375c817100905162c988bc825f04bc0a2439f8e521baa101c20313190a8e151839e8dd31cbc374427d84fa265a2e8c5d1133512463a58994879712444ca4009917200221d5c72b12550b5e16b817d0fe90d964cd83cb07190cce1d58990848f0ccc4c94077848e2752024c0770091076e0ed83648c4b26444b885b08b5323bc4ca44a7894e263212dc72f04b50ab614f82ac83c30784699410593320b3c1a440eb81d6041430986250b51073e3eb81ce8d37265c6cf869a922f10240534911917613e44cc489391262652436c86d132511ce0b98125071d0b4616884728133026469e8d3f09e6342c2ed479382e60b441c641bd837a0ff221ac911122e269a196c98b065a0ac44ed81db0f250c1e3ff87fd086a0a42102c205060d078669a827903c105a60b4878c8a431c9429049db804a19e42194329932e0aec194830884cf265414c804d04cd0ce64c687fd03da079c234875706690cce19c8a2d0665276649e84550ff1275e24f80d90951))) (q (ReplayFast.packedGroup 6 0x1e5a1bac375131d02fe3c380be8fa333cc46947bd99e623ea31bccf30c6d1b1667888fa8b471b142d147bb8d8a3372258c4b10b45171e60e85c68ee73074498422184422fca366c22117e9002e110800a80ff01fc5f946a780fe2fd22fec07f001517163de85c48b831ef45f845ad91a217022d5c8d10bf907fe0ff85c0818b2524062432d914e1b32075c77301d5078e00986a68343078c4cd412182420682118c925046107ae2d685ab03d502d62ce80b485fb216c196425f84be0bf239ec6c710091b9e3738994812f060c04b45178e7a145a2a2c9190a890036034800c8f4b07bc45c472580961f5a23bc45508ed04be09789908dd3165c37445f780ae17da375c99b0596078a157c98d164a1c8415746cd89b61a7434c891d108d0e9e2868779074d1756366873d0dd508b6321822c87cf18142ea421983a20f9a105c21918521c945fa820b128a2f943ae4797928a082a2eac5d504151e1e0ff85fc8eff26445fd84fb09cd1d9e22e893d10ed1c960058bf50c091a6e4c68b250e4202fa046c993011a0254175868287d30fa4392416b9b3e18ec41a816b0d3500b64c681f700591d6e4c582a50155158e45d85628eb30de44d388b10e151d4e36d877e8e771434357879f0f361cec3bc87d70e26228c0e98881056d1cee3cd89c10421122e24e848a842322ec2b0821b035d02de10887ff016d1c964c388008a5b263c32184d50b6e0504296472385de0f6a380c8bb03d50b1636082c4883f0de420f870a8dfb19242c846e7923a242a2f8c5f113351b4e22e87f30f150f6629c8a1707b11b461af811f06a91ab6476899a8a4b342c2ee85248d4f262c04389c48297205c340814b04fd1a864c7891d01ea137434c88a701c5127624e87008d171b1c4b94477888617b43cf847689eb13d44c8451b9322164c32d86a084530dbc114402f8a360d52010c021005e0322118c1a5099e08c2343c8c5025519e61678396812f004c008809681070a7c041898a8a9f023c406854e8ce71b2c11786308c670c143b6463185de0bc445d84110d71189e08f83be833b26440ce899d06f118766ce8da51201086603f88d10bf90686392821903411856365822f0911182e2b08a1f0ac5104e0228043114e101420946078c9a190c281460386720d922fbc0690c0517ce126838e8be30b3c206443793220edc21b43e7824e0f9a2f3cba90a0e15422eac75d128914de5f2875c818f263c48c87aa80f307dc0f78536805b26340168079018d078e344822a839b078c0e644038afa263a1b5c36706d6269207fc0ff0b89078620186f0837b06f40f045bd8d5e22ec43e45a38c6218cc4118cda8b1f2f943ae458d9176182a27fc8d10b7912a622e87fd09510fee16884fe833b1c4c388819d07f617ca2c3c2d10f5515fe119823501bd0aa62f68624805b00b415480c6832f0ce40cb43c1847e0f022aac99117fa05e45f28c27047105c60b8893081cf264c61480e71261037e10989510d12037a2a8cbb11285115e4c6885b08ae06922a6c9450b8e039c6134537903a2542297c6590bed029e4ca83ef0fc6029a071c5a3132d00960ec80e300490dd632185370e7d09b63fe837504d9147e48289928a2f1fbc354878a89eb199c22e87b689cf302460f44c79122225c4d344bd89c621aa250cccf0996251a207c99b02f21032188c40f127d0a0e4c687f30cbe122414184190da61b4422c851706220692138cd331a6a09c42ea87a4832f043c0cb880a893b024c3854485835e1cb422a85e688d3264432d845d0ead0ca6092832888970c142d2443b88ca1ad2206c99b076e0d921d5c95f13350afe0d2840d057d0e9e26d852e87030b644cd433b86e20d52194c3390b690b4e420898e85630c4c2c340f381e61272150c8a70a650a3e32183768257263c32188aa822f045c095427386721a2c4cd4253977e2ef46088c1311d2181c1d3412b825611ba118c727098d08b626d8412837723a40dd422985760d52102c7ff0fee0a420fcc98d0ffa080a076c5b101da13220f9c8bb120507c6093891083b70ce446341c9847e1a1a0e2c4050f7506ee27d88071322000c46b81a88363270c0e487b682cf266c19c893d0b6a05e44c8413d88aa1e7c3cb4101931a10643fe866708ba1282073c17901bf263c5f2857e81bb05cc11540b5932213a432c872d0c4902b635187f880ab0ff400181e0807707b432c81c480631e9c1b88354801b0adc3518729138d00064cd813d13320b3c0008179076e0d92000c13d13320b3c31386150116187409389910002264409e8999059e039c31386150116187409381b108fa12144c681f1131608fc0e8895b0532207c11982ab0062084c4c781cb00aa248c0f180bb0d06059c41d867902020dc418281a906aa02d41b1842f0be208a41cd83ad04e60cea000c03b000206cc23c848301ba037c4c681f1131608fc0e8895b103e1a0c3658233046a1ffc1558181039601444c780b509ea078c264847102ce05d42a88787073606ea000c03b1322003409e8999059e189c30e862b131602b4000862b0c4e00344c8803b015a262c373803b001a203c34786a90fa100060d286a900021a3c3da858f049a0a6411a898f108a084c491838700a202ca0ddc42f06a902ce25282ee815b20e44c7405186720d9201dc13d13320b3c073808b024e265c158835f0742) (q (ReplayFast.packedGroup 6 0xdb2097c7a7123a1a642998593059e196c505812f02d20adc4e7824d066e0a2c0aa80a682a70dd44c581530c86229c26d807509860a6411f830709b6190c48384b30be9130e4c885f089671d5444e43b38ee2241c3d58763097d0dd64ca81530c86136c453845a82d3196c22e84690e7206bc34a86a302d214ca0a9c153047e0d441e68375083226321bac23f0cf20e6c1b782cf0c4e0d8c1ac811f13160a6403e81fb01ae1cfc02686830212156426e837482a70b3c313836306b2047c4c58299075a0ecc20c898d00fa035c39f804d0d0604242ac815302aa19ea220c4410e5e15ca19bc235134100964c5856b004a0cda15ac29708aa0ad2255cbb10335046e08d86828947136c1074489932224f4100446b83161892232c8a30a4d046608c874887ef2ff41fb430386060eec23540ef8d4203ba08bc11701fa06ba22dc53b0d79034649b80d088b3266c16783aa833306644844027931a01f40134033869a23c424e87ff0065114e4a087bc81a32ff460280d10b8d07ee1d982ab03f511464bc845084ef34cc13b8d34887b141c116431b99860c6a1fbc93708790f7649b83f680eb024403a852286371eec18d43c589aa21d2068cbe50a09032668585e280b30b3c261402b878a374c2514027931a016406883dc803f007c01580c88037006c01380c8877b0b0c16783bd132d06b60d68da4880726540d78693080511464b187b90fa110f6602822c88771ca40af443787660eb44d24223914e1d143bc87e5035d02be11180af0eb610243774435874223da150c2a1132d0fce182875a87df1e541f9898b0ffe1fbc364898d11920fba216c50d0bb110ae321843c88031e9c39b43b983061faa007c00f0d1203ba1c2c50709650db603a86f286cb07b432d8344863f266418f89fd06450d460928080823b22ec46c40bf8e4202fc0cd8945133e15346138c05023a2e5c2e0431b92c61f4418ac82319ad0b5e32686430385075616e81d483c30bbc0f084be856716b44a1884310d213fa14ac45d011d08b65f2898f05821dcc27d8bfd0a0907ae2c9859a838b1fbc24541c1935e03f40d7869d124106b641480551a79066e4a1816d03fd04d6282816d0b8903b622981ac81cb229c25540c38f3a0c54228409582fa10da041c08310ba215c365822f026a030c4c9899b046608d4109822f0106217c42b82c901da039435a841707221dec3c1819b121a264c04a82b905d607b4287855c833711cc422842d131503b642b885d045e1b2c4cd8233046a030c4c98213121a1c9404a808310be2164526819b047e0ae44ca82eb038207b44c880ed0b62116c47386b5082e157a0cdc99b046608d40618993042608bc04182c9034202044c8812508b61ad41c8877b108a1e0c216898a826b263422c843a81d3229c11640c3845e1b2c041805d1336215c244898d0186093411f89950d3203a406d845b12ae1b6c332819b0af610ac3f0873a81d3266c061823f132a1a6411a82b90496093442b885d045e1b2c39282330106205c52686b50d86105c1c887070ef6071433280e907de239c36f86e1026a135a0e2c23f132a264422a88e71246263a09ac6c10d420b5a061c0c3046608d4117885d10ae0b24146894d034225b2061c6cb045e12244c68233046a266c041885d10be215c40b82c9034226444ab84550cb21ad436184170722262c2b48707137616043bd87fb0fda1e0c18382ef12b610b42ba84351329023635387e88107020c4c6885d10be216442b88170592030c04689950106263442e88590ffa1fe2061c993131e023c4ca840f132208bc36588e508ca11c449285ae811f1ff43fc408d810626344cd885f10b208fc4c789c30db60b7a041c99b05660b24119823501060d543d3808d076e1a2418d83aa811b02344c9885f10b2263c4c886590f6d020e113823504661b2c04689931336217c42c8857102e0b24047808d1326217442f885910ae205c164898f038a26442cc81eb0bda17ac0418672811f265411f81a1131e26442cc81eb0bda17ac08f89a3026a19cc04782ad114e190c0618788838b089c34c823504661b2c4cd868907560684091824d0f1e229c173851107720ada041c22704661b2c4cd89a3025a13c40d98083038a1ad20f5c99103d60a52046c98f13360b2415982350466084c0468351026e0d543d388d5076e0c6a1a8c99b046a08cc10983ab11a90c6e20687f50726265426e82f7024a2192046c0951336217c42c8233046a084c1a881b30d6a263c424808d0636140a1a8c99b012a1a0c1758849131d0c6e326840506ed0c6627f8504845b101411643018d321f6437b42b393361a2c15982c906320d944ca824d044e1a642da836d0636217442f88591032215c5268733131a092c3c5878f0fda1fec3cf879d070a1a6409287e10d960d4434187250ab2239c26e8301062a14cc284889f080217da1c2c38505920c641b285b5024a266c1598995049a1a642158441131d0e1635a87b5082e1c9438e88e7070a20b445283150a120bec4c74385880a0e122fbc5f7033d1a2e42f885902e61a2c4c982950db6266a345c99b0306060434144c98fde1a2a14ac9910cb213220f2c29503c92006602899e8fef26f40d241ff83fe250c421886912cd1f8e3c385e68fb7141c49b43e78bfe0f9a3cbc5fd0d4e18143bf87968faf17f435386050fd2) (ReplayFast.packedGroup 6 0x22c4c687fd08ba129c4cc82990cb6164c4cd82cf047e05f41ba80c906720b44075833505de12d4384873f0d6201343a581090d0504be09786130256089c4cc86cb1336265448e8991131a164c0a8811f02ee0e344c687fd1322117432d8995094e04d448e80eb0669054648e89910ffa164c1c68396826b030416386f8825f04ac0fc40c9931a26440fc847901161ff422e84a70cb6164c39c83f5066a1c2416384b50d52077c39f81b9009a1a0a05cc99b044e03244cc89910172189c08f86cb02ee01f40ad81590f02190c13e81c7120d02e604b899512b603244cc8233046a0a64313807d02b605640a882850cf6042405c80bb025d032636589910c86136c04b80c90ffe256c4ca891d044e229c34c82e704061fb43fd8a3912460adc21881af05de06342c4888f112a1902064c991044e190c4cc8593019204d448e838d0d960e5a09ac2cf132a08fc36583748193089c32184db114e2644064813504aa0f2c286889d04b2248c0d740c9812e265411982351a3e08fc11384cb199e264427d8bfb172e08342fe860919762c940ff86a70efe186c31a8d0b07a6374c3908d491626095c05f85c1041e301406443978d32247445384db0c860b9c101836c871b1eac4c843759322196c26d86430b2605f41b683750e710db645384db0c86009432d833504b20db431484a884ab2644453812b123a190c26d84130526144c29582590406248c0d782ef0d4614f4381420380ce095209ac8a70d32247432189910b261b2c17383b2819334ac32b8d0b132a32ec6d98dfd17ca04d44308cc30942344c4dc8d27107e159c24a88291a7a14946998d3504f2191c3d785d711f2309c06480fb1b39025e04b822f133600940d14097845e26444cd87c30406266c04b823300be0fc44c84203804a080a04bc99113361f0c1c688a70f8e1efc04b891d0d321cd4113892311d5025e4cc8991132a025c1f8438d804a080a0bec9910b0e11a204bc991133608fc45384db0c860b3c3e687c30b26025c316861f00a20d4412c84a50f5605f21c0c9910b2611aa197c7ef0d8e0cba1bac2d101f901d638a80750e110db620386e482fb04ac19a40ef82fa03ba101c98d0902080a1b4c99117f613ec40040178996333c46689891b66265c1c48d9f1bfa330c2508017019213cc68f816a86c7266c11f843486bb1e9c1aa4337933e083a196c35706d20d520e3c4c1038d0b861ae87a705c101ae45589b700d50c56005860517ca088217ac63f0b210b8e16d800e841f32ec66784cb12c905360a6820e85c31f6447542cb962626ca151ccc3094103866e18dc50ed20d0407041c192a6070207bc3630545006658986fa802f1b1418a87bc802b006400b8015131601f407b428b85de1a940d7427d8c86015c03489ac815f333c4bc80ae83c30b8c17a417b998a335c0bd41db899622220dac3e90c8d066e02580570e31059603380690e31054e4ca82b7088104ae012899a815f132c4b1409386de0aec368406b923a190c26d812b01fa054a012c4190049013e4c884fb17f624dc602886117ca1412012c0250db6013a012c22f004a21c44c8402583b6013c4c681b506de0b3c4c58991044e132c58985ab164a1a6c0cd86a70efe17f4302854d04de32ec2588ccf119a262403e8d491ba605cc368857f1b3a330c66b89410f7a0594667898b009e26344c881b5044e32ec5928b130b561a6c0cd82cf0afe330c66b86a70efe153446684cb12821ef41b786d11b3a189c1b1811f0d9601ac0fd85fd0c0a09bc258898900fa35246e98699012613cc31d883503c2256c05782a71a3e36cc0128d2b1a8220fc40a85c31bf907862798d9d1a12344c6968d41107e20546fe861d105234f468f8d2682cb265468582991a26347c69689b91a4e195c41f84d1102a37f430e88291a7a10440b241db8c86136c453845a836b08bc02781730aa626442ab855b0dda18942f684c8812f06040da813103de025c34141c18fba151209fc44f087e04fa0dec6a70b1e15320b4c179184e2c4c2d58bb11286262c2aa83f711ae125c07085be82cb262c0de83fd01a613642f5873f0c86112a0abc5ed079104be1b7811f02c901c64ca88e307421c7c1708266809f104402780711332052c0b4804f133201c409786af046a055c16581db1176154c2c241698c86136c20988c50256136c3218413118a229c48e86bf0d6a07020abc8671331054e35a832c825f26440278870815f0a6411f8307127a1abc34c891d01c609f426982b7044e0fbc4ec86cb0e9e07841494087875e0e5a038c419131a01c44ca898b00ee013c4cc86af046a0e0430188bb0aa61612038c04f10e22642037c63f0c9e17a42c8406b8f4e0efa027c04f09b6229c321845a809f054c1ba8699059e0dbc31382270da21e9c365809305160dd434c836f044e189c3d382cf0d96024c3688153123a01ac1ba869906de089c31387a7059e1b2c04986d102a62474041804f076e09d41908811079605a2027c4db059e164c1ba869906de089c31387a70d96024c119836306b21b440a9891d1316190c0ac8157025e0cdc35d898d071a021c34181fb075a013c06b80ae80d710a42a384d3056e11043fb807100d601bc1ff428b93220edc48e82cf06de09d41e5828b01061ada145c699123a0c8440881698d621ec436a82b7035e0bbc2c440938126))))) (q (q (q (ReplayFast.packedGroup 6 0x193c1c0403d844e265c11782ef0ffe266c161832d0d96263403e8307055a0a7445783db06c200c410483550e3a00f41b9841b02ed0b663658093002e08bc357899113b222ec385815105dd0af6327837907b50aa6457843100621272150c9d905de122c1bf86d90675051e0498017001e265c076822f131a264405c40e385de107437c8161080a051a05cc2270d961abc49e899b058602e4071815105de1c2c19d80310f0212fc3a7837e812726344ca80171336038c04940ed8262309c5928787023e2e5c0ff86a70efe25143cb80ed045e0a8c0968d0907a613cc4c687211ba635240078d9f044e32ec1078d1f0c76062441a883f03d636944178d271a26128466184e1162604220f5cd9f132e07ac3ba84bb02fa08dc1d181338ce2080c1c48db0825b005c08f86af0a2204b40998991053208f418389d9045e1b2c32189910b2609f431840ed825a04cc4c6807d002e265414c823d05221ffc04940c79b4a07aa049c9910b2619640634017801e005c049899700eb266c4cc82bb046608d415080750341024e4ca8d09132e2664049822f044e132c65d8ccf09e62e5c1068dd31a92347c15980ec8547333c2658634854326641b782bb13361b6c1724017845e005a142c37f056e1ffc51c89850f1d09f64d78a070a59081e26f8d3f040d096669e857884ab19dc6e442438b9619ba120c5cb1b79080e40a866e83d720546de41e59a5a350a0f1cd2b0ca907866958d4283bf17f4304400b801618220e4c5fd0c09071e0058604833b17fc302418f9bfa19d20c6cdfd0bf105f66fe85e482ef272c0f2407180e2266a0b4c169132105be16483bc82d7190c1d3415b8096080a061c79901850566167875282af090c1744061823e0182074c3c11335010e02180e8802300440f1415184fa263a097c3d91325025604a8990825707ac4c9400d80c60032086c451015d042615985c080ff08345f2807e802f266c0078997119623840848991132e26640498b97041a17f427d8bfb0c12089c2658cbb199e374c6a48c27070618d400b4109830606043414017933608344cc823504660acc0de80df002d011e1208046820f092c4cc83b7057a2044278810681db37f44c884fb17f617f430486a70efe186c31a83d302d6258c466836917ca2fba05bc99101da0c740ab4029931a034c01480b6813f016c04f8976820f0bb40838682819b26341ef80cd020b106c2c040ef9976005a072c6a90191038e3ff87ef12b5025e65d82a280d71c34135400f845e01ac00787331319003e0078999059e266a007c06b131a003c11780e4801f08bc035898d001e26641b780e3012e266c19083490d62047c4cd86cb0ffa0dbc1ae8699123a08d411986db0dd609d436a80ed05de04ac06440e58d5e22ec095802481c708bc03580e30e662632071c99b1332025c4ca86db0819032e36d81c8804b1ff41a3400f80d6263404b864309b6104c012891d04b608bc3fe800f0d6a1abc07287f710a604ac4288346801f266c4cc80cb09e2016400740cb93321b6c16f4025812e2654012836280eb13c439b4025933601d44ca864309b6104c453806b131a025c477802501c61a3c462846f01fa1b2c11787fd062203bc1784075812e01d44ca836280eb01ac04b898d132a266c4cc836f06421ac447784db0c860f3407e846f114e1b2c11787fd00ea032c09580c901df0cd436e83b0819726641b784db11de0d2440182a081931ff4384406b9336025c03e81f700d608d447e82cf02560b6402d89771332027c11783ec80d701ac04b80c9046a07dc03e822f020a009407786830572016c4bb83ed013f1ffc3fe8307013e032a082c0c9044e025c007406b9336229c064869909b6247403582c9058610a2035c0c9020a052c0354105844e0324007809680d7136c3218413118a229c035400f923a26641b78105076e043445386990d961b6c11a823305ce09d4084823f05720f2c00787b103c20b52084c99905bd03264ca80c9133204ac4cd8299047e08bc18383ec819303244cd40eb85e2156c38540c9932a08fc04b80770d06174204bc22f012d02e63578299047e0c1c4ec40978d96264405c82270256025c0ee88a70d32136c321891d0b260b9c1018923115e0cd417782b7035e1f7c51c87fb0e3a16240b7818b0b6d02e611780b9133600944ca823f05320c1c1f640b98256266c0758991012e265405c80010192164c0848995053208fc18380c913221b2c2c989230a92150415489728213190c29c40eb932a032404b80b9046608d4365899901d6229c26d8643053208fc18382cf1322164c315821304b201441a884a50f560cd2075c9910c86164c41040c98cb2264205cc9910b26025c321852e812f264405c809701d608bc14c8991017224f42c98097131a11a428d87fd025607e431486cb133603241b640eb932a233c4c64097845e264443880b9012e266c012822701d619644c840eb9322164c49e84a5091202cc25b86990d96031c38e87fb0fda22c44318381114a1f8405840979322025c43840b3932224f424480b2812f025c4cd40c7932224f424484a50ce5025e04b8995053208bc4c880b9127a164c11f895b004a1b2c183858105e2063c43184710b5e189422a860d0ce613644c884710b26031c2378913033902e61178991017204bc36580b9132204ac0fc86130c52) (ReplayFast.packedGroup 6 0xb1c291407982ba168203ac7fd08fe10543d240618d5211ea01ec3a1048a0202016c6af0fde04f2014c72903890086007898d132601ec0f7849303060bac341401f89961b1200bc017105e367447f8389003d006e0be8236802f347c6d98d2703ca20fc46f8671002e006a00fc66d0041005e6d989991b9637346e18dc50ed236dc1a081ac801f266c0078997002e00a400f87f30d8e08bc016807506221abc240839f119614543ec825b0e520f5c201807905861b1c01688cb0fe608bc03a83110fb21ca41eb84030d5e12041cf895912a6018445d8233046a0a341d488e504e61c4c38882fb011e046401e808d091e1bf203cc95912a6190c394807909aa190c3ce87990eb20c4c2fd894b10e901e6449868d118a026a01ec653033202343b2402d845e0b0c3f989910b26196c35986c7044e1f6401686af0a361224154402d8e52264411382c30d8e1acc32d85930fe626641b782290f020544170837f067202da00fc99b002e00a400789970586089c00f8093007a08bc05c8017001e265c161801f0db6223404f801712b2254c3f78029001e265c1618729044e007c049803d0d8e08bc32186af067223d41da83bb0a7e01743ce87990eb20c4c01680790b3e18841e2809080f3003c4cb82c3003e23dc0078997073a005c01482c3044e007c049803d045e190c4c681f7051201e43f381b3065a0244288827c81731cf405c86430d5e1fbc39483390a7e10ac04840b98db6027e14688c6805b0a1c45d802c81371afc13e401f802e00a404989910e521abc3f7893d027a003c4cb82c3045e089c3ec86c7003e047c0a882a8803f005c3f78029001e265c1618729044e08bc321809313221abc49e813d1036164c04882010cba193c04d89910b2624f4100864f0cba1ca44a98619003e10e204dc39f03ba185c00f843881231b1c3ec86af0fde0cbc17782a90862024420583db0a2221d4346869e8127003c4cb80751336024a00fc01f11460b72049c9910126005c4cc800f132e0dbc4c882bb06aa04c41f84093805226640078997002e1b1c113878106b60d5c1b7898d03f6190c15d809300fa1ca414685b302a2035c170828508860fea049c99902e6164c4cd8991076e037408385b4811b131430089a680df05b42a8401b831e006a02fc17d046d00fe6e989991336016407740339a4e066c4994029801e26544cb88cb1322005c1198235022a0fc2010c18f1b96006e02f8236802f08bc00b8733045e006a00fc41d09aa0ac443a401b9336003c4cb898d00fa00cc68f82c306c626542798227164a005c01e8b9703fe00a468486af03ee374c6a486cb00de36c404687ff10962f945f780930042007c00d80d3007d02360078997006601bc3658d49131a347c1618363132a13cc6678227099632ec5928787002e00f45cb81ff0d4e0724014808d0c3618d468483d30c722ff435787211ba62f940758bef0e2a1c3c6028807133e083c2e68d130942330c4308b130b89024e5fe8c051b3e333c2658cbb0f0e07fc35381c9011a186c31a83d30c7220d44cb88f10cda063c11b817d0976372c46f883f0312083c4cf81ab11761c9203cc39d04660b0c4c6807d0d06268c171832d05ee035c19d80cc807b0b0c4c6807d023e046c1e788bb0da20cb402d824b02fe03341b987a301ad00a6019800f132e0b0c1b18995131a01f43218017127a164c11386af03ee1b2c11982350db601e43ff87fb0fda212c049803d0e620ae43ea802905c603cc0a884dd03520bbc2db80050e5a101c37c88ad013500f6019800f132e0b0c1b189950c86164c4bf850102a200f203cc6cb0066003c4cb82c306c6265400b893d0b26089c35787f90ba601e404f873102a20a8204fc7f90ba627642c9897f02a21db4150874d0551026e451818a812707dc03e84f1013e268a03cc6db046613c44d1897f0c6616e2037c6db046a08cc161836f03420eac1db86bb09e20e4c17b83548067005c4a4803280bf12ec0be40339a3e00cc4c8899b046626340378b9700be04aa037c00f012608bc6e984f300de34244cd82271a92367c66784cb19762fec4c884fb164a1e1c0ef81ff0d4e1dfc30d863507a618e441a898d0e422c4c12b80bf0fb6083c6028189107e07ac6d2882f1a4e344c2508cc310c22f942e2406f801e265c049822f131a264400b812d017100ce019800f01da0b643fd8643044e1b2c049898d00fa005c4c8893d0b261cc43c182ad013600f428084a50ea2246c48a82bc80670b643ff800f132e266c1618017131a01f401980c50da100ce00b80930d5e26443ea8d1f05b21fb43fd82270d96263403e893d0b262e5c03c86290c321ba424480b30d7e00cc34688af0df20b9c3f0851d035e0adc142858901b201bc1fc4079812626440a88b97002e024c00780ed0d5e26443ea8d1f05b2266c11382350d960bbc01e82b9037200cc45787e10d5e26443ea82ef0fda1fec321893d083a22bc37c80e3146a101c13f81af0b1221fc1fc884d02ed00ce6a4800f1b3e024c27981471a12265c076822f199e089c2658cbb17f6264427d8b250f0e077c0ff86a70efe186c31a83d30c7220d44cd82c30d96005c357898d0e4201f449e8dd3080200c46d8871d08362c4c05f8109041e062441f81eb11be3694338882f031e349c11b8d1302fa128425d8cc31b9601e4014803282ef)) (q (ReplayFast.packedGroup 6 0x9ec0154283931a1204141407b80f601dc3f5837c84d30c1448b41e5914215c4294415d92ba26320a6c4db132a229c3ec869904d215f2015c09702ba19c40bd814d046e079401541a58d0e0692158c86103ed0abe3f786908553265439487d905860722152cbfd17522e5c10089670879096e12d899482232f9408883dc854307b4303428797fa0a1a14ec98d164a1c842e7428982fa05b40bd84271b661d7a143cbe50e350a1661482c1175213fc497427f9b6221c46cf81a883c3135443740b1816215f2019cd0906361dac684899503120784019842483eb26543ec85d5010619fc34c88a703ea08c2112c4070ade089413440e59322199c20c83f501c9091603a8ba90b7e091200cc507131a2c94390801884fb101c0b5427793360b3c2074273964a1f8c5d489b3048b141c4974229933605e42f841eb807608a201ec99b048a26441d0803d072a07aa076c2c301d900665fd899117522e5c00c4271932211540718849121d01b64538995123a1f6434c806c80a706bc396805284770b3411d41859322138c27a866708ba0614028413f8e8204fc15f4269880e26d212dc7d908750166128805884af229c26d84fd06ee14a428882d684ab24743ec86991355090602182be80b301640d4423b885601ec0f4817906fa181c288821684731cd4391422d8996114a0e4c1c902bd08a635581c283ef12c40fb41e397f602b2098c13108a6078a103c4cb126508063f18ba9172e141c4b3892e802f005c4cd41ff8ffe19ca00fcb97041a06ac3b58507003d07ee265896283ef094418d81e283df21ec25e41eb82e6038a0f3cccf087a1dac0f3418d82a2349c11b897b0319006e121801a833705440cd8236839f333c4bc81ce83cf132c49941e59b8e033412a41e3831206a202fc835107e017a066c0cd1b3d071e01081c683bf08840e341dd8d9a071a010c0210d9905fe0bf86cc80bf237c101805e83b70f7411641ab831202fc27981aa823f047c05f8d27013100263f8800883af1fbc2de41cf899604f20e2cccf126a0712096c4f3025907264aa8296813f333c04f4177923a0f5414b405f82da05dc02f41c58996114a0d8c4cb023d06b66a4894f11fd06ae6858932818b03143af41a9907e06762f0866d02a2063411b401b82da05dc00d419b82fa1d7c0bd41499a3e05220c7cbe50eb9063646f816d02f900862d5802100e905fe3f18787095505ee6e689a882ef372c0c6416d9b9626a20aecda71b6d05466e9818e829b374c2e441498c6e078a0a3c3d303c504f64c48638826318dc31c412d8c6e18ea095c9370999047e4a08d14811f08ec04740ed884203b2069c0d31331035e2c980d6821309dc138403d807a266a039c073131d02463678090808b0abc4c68b250e420422021c0450085046e13782a282330f9c151409580ba025208bc11712de0b4208bc4f7131e0034134872d02921a7c2d2410d82e6126a083c99505a60a4c2b941038c1612f40d740ef8306060434140ed86be049c1aa8371099100963548024818b20bc4e680c481d7066c1fe40e3932211542f6833281af24f427786590909034e45d86af0b06139416486031391021e1cd8086819b02146ce40c58bba204a05fc69703c9001e1a18007110502f64c881a5104e13a431240b99a3e1dba05bc38b08ca269a056cba9172e141c18c401d803a0d3204fc17b1a25026e45d84ef06f5025e6d38240812710bc1b58354811f333c0ed408d840619c42138db2810b0e24419407f89de22ec20c866706f501e635788bb0d961c9203ac5ab0bcd01ce2f681030ed901c636687e880d71ff4035406f8a0e081a02cc20f031100b6394893d0059014e21f876c807f19241798379039d008603782b2803f154411c4017845e003c00f89910042252400b401f932605e424340178042117400b800f132604c44cc83bf0f4e1b2c02c82cf01120a343e28233046a084c486834503860b5c1b289cf00ea145c0d8892500f21ca4038899511c2265a00bc00f132604c44cc805919761b2c16783bf004230a46a480890f8a08cc11a83e517ca2e5c109807f13221dfc48681c305ae067422e8365128a186c59182a303fe2fbc2708017049a273c0d88071007d005e0078c29132604c404483e517ca26643e28b97046608d4109890d164607fc5f784e100b232ec03f819d0efe186c4a282a31a9200fc010800f132604c44cc83bf0f4e01646a487c501120f941198235042624340e1899106ca30a45cb807f0efe251465d8be5033a186c1518b2303fe2fbc270801713221174007899302621ff420a8405093e01cc0eb803e802f347c2658ccf119a262404b801f03c611741678dd30ffa014c49286a9002e1e2a029c021001e264c0988999046608d4109890d01120f944c887c506ca347c02c84cb19762f945cb807f033a1dfc30d8c29128a0a8c66788cd13122c8c0ff8bef09c2025c00f81e31a921b2c1678dd300a608fc4ca8d0909e6023a038c99108ba1e9c3fe84db06a2023404280930b2a24940a2829300e20532049c99108c20c143ab84a5022e1e2435180ad0d2a0a943c682f90e85021620a8405093e01cc0eb401780a2265468484f3002d01e60f3899108ba07b43fe8079010a1d5c1fa82c70f821bc2048c47f0cc5023e6678097002f36cc4cc8d1f021a062441f85e11a26349c00b408d817a) (q (ReplayFast.packedGroup 6 0xfc0c181810d05014e6d98999132e367c1c4819c807f265402482af0652096a015c5dd04b225ec2f0802a807b26340ae86a90da5006668f801717522e5c283801d041a15440ee8c29128a09bc151899b13320b3c6d98ccf000a13ec11f840f17f62f9438d82c112f202444cd823f13320b3c01e801900c200fc3638a25133608fc14c8845000a022401b80ad0a16143c3a0804b00ce01cc029806f138d02b62648a0d066a08cc11a8407042603ec12b8996812335241138233046a32ec07d84cb0ed6367422981ab029220fc26888df015a19c42eb81510c8e08dc0d8817d1a4e03140bd406f8d521c9a030c019007a266c11f8999059e103c0028017019a00fc363899b047e0a644228037003e00e201fc125071e060c0c08682807318f4264401f8532211400280e3067224ec49483e3007e265a00cc03d199e005c5d48b970a0e00746148945000a13ec4cc899b17ca08342a882cf081e2fec38d82c112f208fc14c88451a3e077413782a31b6602240b985970b2a23742398061038623842878727132e36743a080390d521c5c3d9845d08aa0fac1c38761131a2c946858721044e07ec0a38cbb05de00643b584b9003e081c5898769023e1774268806f11be006a01ec99b000a022400b8511026e00f43d081ed042e181c0c18682807b005c2888061000a266c4cc82cf081e08fc14c8845008e04dc09c8227000600f40718997127624a4168803f89b617b4044807301221db40fe826901fa0794325803e80071b1c11f8299108a000c1778746812317b407c876c80c3005c002899b13320b3c207823f053221140238721199e2ea45cb8507003a30a44a284fb17ca08342a88bfb0e360b044bc8d1f03ba09bc1518db3011205cc3c988e1132e3674030823f000a0b3c22e80910071018659289670a0a175c0e289350292089c65d86470996229c0d8811f044a2c4c69380491a3e333c256820d0aa21c6c16089670a0a175c49a80eb09a20ff41578d0b04b20aca024c21705421e82023c23f131a040437f8667083211740c2847f0f9e1f2401c804700921de40d7821d018213a403083868093044c168877c808f1a8c0a780c8807324943c98516806f0014044819303d5000e363813702720ae414c88450a22266416784c9035e0bbc1b88003080e0e1c119834f0d06011c35883b90092265c1d0843300720c7c01b8308819b033430540cf97522e5c4b3820d0a0e15445f283dc819b00c411240b7931a1c845928be504bd02563578005002e13bc2888563026e04e403f898d11760a6415d823d060e1b2c07186b90e1612f444088870436017610b87110cd20bca02dcba9172e259c614820d0a0e15445f281da808f229c11281e104c5007610685510d9a2f943ae4005845e02544cd8991000a0b34399898c800b08bc0024007843e010c0d24005802e2ea45cb820d0a0e1544038805b0c8602544c8899b02f20c545fe8089199e22ec02389951a12089c65d842b0996219c30d86350586347c27986af0e6609444c68b250402259c068820f03121b2c39282b7016e1fbc3f687fb1a92001412685f304ea231c4bf881f055a0e746d88be5076a10c428280670886201c373810710c2367c19e811d03ee18bc17f8006800b264402d899b012a011c4ca822710ce005c6848ba9172e0834283855100e20c5465d861b199e132c31a8d1f09e609443998b2512ce034410781890d9602dc3f78d490ffe10ac45d86af0e4a0adc11a8233119a2ff4100898d03d20b0c0bc8089019a092c15c87eb01e62f94282800500ce0f2c24888071b3e049414b886102ce0edc3b581611b6204c402e801c800b26340d7828b000a106c48f40cd92fe0ab40af40b79176265443386af0e4a10ac0bc80b70552352205bc99510ce1ccc4c681e90586190c0bc839107da104405b824d0e5609d4149897f118a36c410f84cf1b3e03f441281a8816f265421583ed08220adc35788bb0c8614340e483030f2a1f843ef83a5124e24e405b86d70eb1011e45d86430a1a26440bc82990452232c11f899709b621d411a86150d5e21141f6898d0a62011c15e8584812b26444cd817900b6022400b8999059e0edc04a81d1024e08bc16681cb131a07b420c85f105be16d44ca87310496092409284910ffa1b2c11a82810d06048418681b90216265c34c803508ce14641364035932e0dc40188355064a0b540aa803510110256117899b132226641db8179019a26540bb805b0c86143416782df0e62092c12487eb0856124417786cb046a1a0c18684dd10ea0c9c2b8856d0ef2057c15b86930d461f843ef8589070e22f40c3898d02c207a404a40cd9322266411440a38c8614344ca86990922022409381b7051e088c204879b014d016e117899b1852005c5d48991011208645cb820d0a0e15440388945050e1f5c66782a300b6147c4c68b2312ce0a944bc822719761dac1138cbb045a26444cd81790c2a26646d9827705be26546848d1f051a13cc09681e71a920624693883f105e17840d6809d803619c4066819a80b726444cd8179011204e409b82b908b207cc4cc82c70d960d4c341897f0d5e1854392898d0476065402d897704b602740518291020a033a0c6c66d03190b1e09c8991133605e409b8459133208cc30a807b13190af619c866a81d7062407581aa857704dc02386828567) (ReplayFast.packedGroup 6 0x9543ec82ef12e600c437b40158006004c000899b000a1bfc16689228023000c11380171752265c00a899b0006001400980010dfe1b2c16680030026000400281270112074401d84190532266c11f820508ba275c4cc82cf0b26004433d84090046007c093837106aa08cc34181550d5a084c0cb8558803f1c34382834700d61c3c1fa86a90f0a113405a86e2802b2c940bf8089000a07444cd801300021bfc3f1853709f60b345fd8be50e36267c1078cbb199e2334265800b0c3618d436587211b3a36cc5898015065603fc12e88610ed6052449980bf09a206a43368d4902a2070411b817d02da237c00f841107fa25ec68f8d26803f0a644cd823f108a000c4cc85bb003e03dc11f82cf024e02241b888bf06aa08cc11a83590d5a25ac68f80411a4e04244bd401f8e0a1c541fe80b8803b0734049401b80d2015c20c8899088e18442fa401989b6190c0ad40138006049c3e2899a801b265448e86c706021c5412d4003802e2ea45cb820d0a0e15443668005000601fc5928967025622ec277899b03ba333c27d8d1f127a1abc00685930cb2143421683a501361594222848507fa105c2b8806702ca0f840678227133e32ec13782a3119a1c3c264813d1a92004c4ca8d09056e1a4c10785890312221413f884f09d60a4c1f5857d0ff611d2009c299047e1b2c422870a801b347c00b8ba9172e083428385510d9a0014001807f164a259c095898d1336333c27d80891852082c02d89450b46004c4ca8d0909e602bc0a3818910ce006400989950006219c2658017000a01fc592898d00b62ea45cb820d0a0e15443668967025630a44a28d09015e347c27981890416168c0a38721199e14441138cbb0ed624cc693897b0bc2006c357893d11761fbc363800d005a00a4385821102062204443805c8037352441780611b620e2400d8be5012e177c2ed8b13036900661be822717ca2fec65d85050ed6175c10386471a4e02642ed85e104b201846d883890036031c04b8d9f0bbe07d46a4401380061abc002893d002e01fc4c6899b01120a6411f88450d960e4400e8139026e1a0c00c8013036601340c18353028a249407d854f02ae128c4cb401d87da01e449e88bb09de0df413886b903de07ac4cb864d11c2085c2a186aa8033000c3578005127a005c03f898d1176266c0448299047e21143658233046a1c2c03d8213012a20f40594003800635244cd8db3002e2ea45cb820d0a0e15440ee86cd199e347c00e89951a1213cc1138cbb099600640bc81bd0b1e09bc151820f04a2062441f85e100c220bc69384ff1266013c3b54019802e001400c850d133626641678003003a2654113801f019a132c65d84f31a12347c6a4842d0cb2164c6d98ba9172e0834283855103ba1b3466784fb006e093458984ff0256186c31a8251006606bc44e87fd005500de00e8995000a005c00c842d0a1a266c4cc82cf0006089c00f80cd099632ec2798d091a3e35242c98db317522e5c10685070aa207743668ccf09f6273c115877f01c6186c0d786350d46094414a8b13005500ce4ca85ed056a1242015c045016e267c3b58033126620fc69385e1105e018200fc99b13320b3c00c8003003a265411384cb197613cc6848d1f1a92001400b842d0c8614342c98db317522e5c10685070aa207743668ccf09f604e409b81bf08b20ae44e7808117f61dfc07181250c360bbc31a8251003e136c34c80430146088c1938b130e5e1cac52186a30f9613fc1188589052a24bc415829d133e3674158401f932e367c1c481a917ca062438d8336803b001400b8019085a190c2868593133626641678299047e21143658233046a084c028840f022a038c4cb82ef0e8e088a001c005002e006421686430a1a164c4cd8999059e02243f782270006265440d87290fb2007c4ca87d90e52206c363842d0c8614341678139026e06fc15c8081007e04942088407064e08e4267868d0039007e06682af056e00fc12d857d0302283c08b401d901e1b8a001c6c70fde001400b8019085a14342c9899b13320b3c207801d002e00144cd8999059e006428687ef081e011c113842d0b2606fc001805101c500760668039047e038c168801e8033005c5d48b970a0e0074106855103ba30a44a2826f0546001427d8d1f0032265468484f304a201bc00b8ba9172e141c00e820d0aa20774614894504de0a8c68f8019132a13cc68482511336333c00284fb0112089c65d820f09961b1c0c480490a22142c5f280371336005c0248be50a16143c68f8019132a13cc5d48b970a0e007461489451a12089c1078189099632ec394820d0aa2077413782a304a226641678db3199e001427d8173124a1aa41468793045600f414a81e317f62c4c3908b250bae02dc015403780a6265448e803700d9014e029897b1a4e24cc3b580e70582076c1a2871b12ce236c5fd406f9a92089c6148db3041a15446678cbb041e132c0c4883f0bc201844178d2712661dac08882c080c323fc04e402b811e09ec256809f0055012600c80171336266416780050112018468f8019132a13cc00b8ba9172e141c00e8c29128a3424113820f0312132c65d8729041a15440ee826f054609444cd8999059e36cc667800509f6022409c8137057208cc1dc81a100922fec0a68285132e367c3b5838909a224cc0c64061819a)))) (q (q (ReplayFast.packedGroup 6 0x24c3fa819f03b2035426e81a70b4e0c14055401b847e1742004c00900020fc44c84009845e00044c98009131a003c1418999076e0b3c00d828d1305006e4c984810cbe1a12004c001132614340008993001e006c0118027003e265c015822f0d5e1b1c3f788bb0e161c4c3888993132a068c208800905860a344bf825b09ca1f4c10e8143028200b44c989270f260de4322812e805b162c016895303aa1d62016c6af0d8e1fbc45d870b0e26264c4ca81a308220024161802907a203744bf812f10da096c322837905ba0bec49384ec8057007c4cb80230002264c4cc82c3003600a41e880dd0c8604ba00fc22f003d0096453816b080e1f2a00fc0011326009c33f80250a1a00044c98027132a1ca448e83cb0382006c4cc82cf0056256400f863f025e0a3406e402b93320b3c000801b0cfa0a3406e4029930208d436d8458804b075c0124027804e00042868992804f08bc3f786c7047e006c0008993001e00ac00481d700f222ec35783870e1e1c4c013824712a61f1c46582fb132e087c09f85d5057e09ac34e88c509ca1f4c307816f083e27444938029027500ae00d8001132626641e68643025d00a606d878a804f120c4658997004b087c15f4023803600044c9800f0a1a190c097817308561fbc0128001132614343218023025d00964ca8729029a265c154828d03e61582011c59f0b3a232c1e689970482266200dc22f162600044c9800f0ca2008c45d86af0346152c36387ef070e1c44389801b004a265c0f6865f083600a44ca80270e521984262849106622ea432c8315184e2c943f18071128a046c6848d1f09e609446cf8db10a6a2efc2658ccf13660fdc057818909a219b40a8823702fa05b446f897b1a4e24cc3b58227197500a600089930046194445d86af0346152c36387ef070e1c44389801b004a265c4654025838206642c2401b804a00044c980231a3e194433088bb0346152c36387ef0d5e0e1c38887130036367c4cb84110e1e201c0008993001e2ea432c8315184e197c59287e300e2251408d8d09132a13cc1288bfd17ca1c6c16080af031213441c48721162603fc2eb809f1a4e25ec1018151046e05f40b680c704b2176c1138646804b00044c986510cc2008c45d81a30a961b1c3f786af070e1c4438980250037020c0e083c3003500964cb83a1047e0562011c28d13320b3c36d822a803f1a6439486c70fde16a4460837902c61e6406188b5113e074c2638972803b0b04008c31b0ed60624499883f1a4e0042009c9991b660e240094011905e004200dc1990f5100264ac80088023178447f82430021005e41f80138cda237c008c151001b05b40be8236800b258c4998149017e017a001c06701ad00061178003024e08cc008898d000a00342f5800109de0744044893d0eee164c24c82350a410046002800d0bd600040018127002e16340088766801b00040028003024e02240e8803b001a004c4cd82c301de1f1416686cb11c600564ca8593117613bc49e86af11aa189405980e30e4a17a42f78387090a239c3f687fb0f0621fc262847502bd004e0008733131900360028997001a21c2008c1730c460852006c997000a000400181270112074401d808313361ccc4c682cd132e22ec277893d0d5e1ea43db887908aa06bc3658724800300140018127002e02240e8803b0026266c0008995001a07c4008801b131a0b3449140118006049c4cc899b059e00341af8355046a08cc36581f101de0f3c0008995000a004c2c982270112074401d8011059a00544ca8593123a007c17789730e3a1fec2088417035e239c0a9882b106e223c340848d0179005600e824d04960ae416280f5061e0c5c18583990f5a0a5c00a401d824e0b34167835f06aa0d9c07783cf0112273c00e80e301da207a00ec127039a10dc3c84015932a022424882ef0e3a104415b815f07e615ca008c003002e00340f88013000a263420c8025089100364cd80130006003400882cd124500464c680170832004c00289970002265400680650006266434c891d13360b3c2c981270112074401d86ab0dda1bfc0e583b705be18ac11982350322092c140845f006a0c32006c6cb000226544cb891d044e1a64006829f00460bbc1ed400d8006089c2658ccf1976005c5d4899700022c4c0e3802100ea265448e80110a6e186c31a899b059a2fec2798d9d1a12004c6d9800509f600a4001899b0002265448e8011059a266411382cf000a004c2c98127006208cc11a800d0426007c1778015049a0072014c029132a265c48e801880530bbc264806b0e3a352413984111a3e267c3e5805880472654221879f08c5007e07183cb049a273a00ec001132a247400880031332089c34c899b059e004c00281270112074401d88bf116a00c437c80b108121f843ef80a9014e0b740c580d908460bd200ac2ef024e07440448291108a1b2c119823512e625ac01880bb08da1be2008c001132a26644cd82cf0026000c1138005024e02240e8803b131a1bfc08084190ffa11743658233046a084c008824d092225cc19a8031026900462c981a1139e202c07284e910b500064cc899b059e000407788e28003265c00a80111a16266c11f8299000626641138089000a049c00980010dfe1b2c07b82cf108a007c4ad881f046608d4155817504260e6c00e401f8d32) (q (ReplayFast.packedGroup 6 0x8d45f282210efe2514466813d106a004c41f818908a61dac03a80de803f34241288835002620fc0c4820f128a00843bf4019933236c449e88cf044e12945928cbb003e1f8c0bf83830efe18d44a288cd027a20d43368151046e05f40b688df107e062410784531a121dac11f857f078d000e00d80011326003c216801b000a00644cc88cf164a001c27980011326003c0048d49184e089c011804b0005008e6cf8d1f132e232c68484cb199e2ea43f181dd19760e0c31a8251106a05fc4cc8db1003e19b40a8823702fa05b446f883f0312083c4a28be50eb9007e45d84ef0cb20f84208837a8033089c0008993001e2ea4003899700122f9411088cb1a1200142798d1f1a92309c00c883f0312083c4a28075031d00660048d49000e367c68f800509e6265c4658d090996333c0008993001e2ea45f281df184e089c65d83830c6a094441a83890036080c0098151119e08dc0be816d018e20bc69389330ed600044c9800f164a1f8c5d48c270a0e0b2c0ed4007800a13cc0008993003613ec68f84cb199e00246a4800f1752309c00c8085003e006400d8871059e001c014812907a208cc0d040079a3e00142798019119634240008993001e006c5d48be5044201d40c78c27023209444a2808509f62e5c003850702220b0200fcbfb0016008c0008993001e248c43882cf0d3219642c9800900fa089c4ad8299047e0e8436587ff05560a9c13284a505de25cc339838706e2283445f88b50d620cd400f835f053600bc191810f0c4a08742f785e9014a11d437a40239a12089c65d807500420e0c0c78635128a0944016821f004500b66d9801105822f9438d402392ae052c38040198002264c007801b085a3674002891d0002264c007801b09e613ec68f84cb199e00246a48ba9184e006400d8871059e0014015802307961b6c13a4023801235246ce8d1f000a13cc0008993001e006c438802b1a12132c6678ba9038e309c1138cbb070618d41288835004201d41778023000200b44c94023896e1f2c6d9866d02a208dc0be816d11be20fc0c4820f128a2f943ae401997f6002c00c80011326006c43882cf000a24742c9800900fa256c11f87ff0062038c23b85010aee099200ccd09044e2c4c65d802107061dfc31a894504a2083c41a8189004a20fc1608273129236cc46f867102a208dc0be816d0032008a018c6cb132625cc5068335005b018c453827c80571b6c2f840058002264c007801b0cb2164c27d80090996333c6a48ba9184e2654685822712b608fc65d86cb046608d43ff801d05860f1c46583a117f6248c1328be50016129411083830c621dfc31a89991b6625141c488cd000a342c0048995044e00046138993001e006c6a486cb046608d44ad87ff003a232c11f82c31246164c32c83a104ca1294318899912e6283419a801f09f21b041338209049d00166cf80050ed601d42bf401f880e0a3a00eccbb047e13ec68f84cb199e2ea44cb8d9d10e20b3c0d08be517f6248c11081df09ce0e0c4a28635041e051c41a801d058201d438d401d999e23346ce89971a3e132c3b580251a6634d413c83fd0f5e23e403c8db30009006e00e801b003e26646d882271a3e13cc2658ccf0002264c0078733164a1e1c61387e30fae18d40048991119634241288ba900e2251410781891a9220fc2f08cbb17fa141c0168d1f0996333c59287870002309c4c9800f0fc61f5c31a8d0904a22ea40388945010a00ac008402d9b3e237c0998151046e05f40b6817b1b8637143af888b069620bc0dd8d2712661dac1608be50e3500ae58989b307ed007e00d82c31322007c014812907a208cc0d0401f8002264c007802b17fa00044c9800f172e08342f3801b0012264400e8d1f09e60edc00f8d090996333c61387d70c6a09445d48071128a0e243908d49015e062441f85e1000e367c00982030e660544592823702fa05b4063882f1a4e027c5898384800f34242798d1f0996333c0048d490002264c1138cbb002236cc0a5800680572e5c10685e70a0e2ea461384ff07ed007e16180ca80370074015801b003a265c48e8d9d09e62ff468f84cb199e00246a480011326003c5d48c27059e007c6848b130b5601d403887d7128a18d41288835044e32ec012820f031220fc013820302a208dc0be816d11be36cc3998273136605c2015c8671331009e4c88dc31b8a0cfc44d81bb0aaa09d41e58022804b36744cb8ccf015e062441f876b1266349c41780c7011a05441448236804737146e1889b0049006e00e89971b3a13cc4c88d1f0996333c0048d490002264c0078ba9184e2e5c14785070c86219c1068407133236cc16785e709fe01c43eb83f7128a18d40e78835004601dc00d8682804734240578189107e237c0468151046e05f40b687cb0796110c0868274803b26444ca88cb0996333c0008993001e2ea418a8c27001226541138cbb070618d44c880770d060b6c4ad87ff0db61b2c11f8d0b17fa347c6a4899713a2008c09180f1003e26646d880d3084e1ccc03c863100aa2c9403382510fc6201c5f280710e36251400e40239b3a265c2658ccf062a309c1c1863513222e5c283820d0aa213fc03883f7128a1dac4bc801b133236c42138004803f00244c8807700fa1a0c09180f7047e0b6c36d808712b60a9c15582990002264c1db83cd0216) (ReplayFast.packedGroup 4 0xa2009c0030002264c4c68733133200140158995083207e423c81010ffa265c48e8007049a092c248889d05de06bc3658683019202840dc86a905f9002e5d48b970a0e0442003c6db05bd00162658ccf0002264c007800316461f8c3c38c270fae18d45d48071128a2ff44c6873313320b3c6d98d1f0012352401589951a1213cc128800507122f9438d82271976004415282c1005204a4091825302d20eaa002cd1f1a12132c66780011326003c0018b230fc61e1c61387d70c6a26542798251175201c44a2898d0e6626641678db3001235244cb8d9d106a089c65d820f004a062401380168007347c2658ccf001235240008993001e2ea4613801b09f6164c32c800509e6001c4cb8d9f00062fec00580190002264c0078ba9003613ec0018bfb0016248c0038d9f132e001427985931a3e132c66780091a92309c1138cbb070618d400a804b00ce038c06b833901d234241288835002620fc0c4820f128a00843bf4015844e00044c980031246006c32c8009003e00540ff895a802b1b2c00a401f8996333c0008993001e2ea400d84fb00062fec0058c2719760e0c31a80071b3e265c00284f31a3e00246a4801f0002264c00780030996333c5d4801b09f62fec0058c27070618d40038d9f132e001427980091a3e352411f83c70466))) (q (ReplayFast.packedGroup 3 0x264c0078009000600144c88b13184e2ea4591817f0efe25142658ccf0f0e1f8c3cb863509f62fec4c687331b66266468f8d49132e367400389970002264c0078009000600144c68419132207e40458c270202164c491873313320b3c3fe8d49047e089c1198235003a342c48e803101c6140425782650c9a0982003c9951a12089c279820f197609440c48835107e009446f82c10ce209140a880e1001900160008993001e0014216800509f600044c9800f000626343998db313322ea4591817f0fc6347c2658ccf00123524613802b132a342427980130712063c5f28945023209441138cbb00220b04005800707a2) (q (ReplayFast.packedGroup 2 0x263c68f84cb199e00246a480011326003c5d48c270006263459187330f0e1f8c0bf89991b6600144c88bfb0f2e1dfc27d8635128a001c1c482271976002c0008993131a10644c881f908fa164c491873313321ff432f80e90d960ce427a80e509d2115a005c9951a1213cc128801105822f9438d40078002) (ReplayFast.packedGroup 0 0x4cd822f1316))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000080a0000000a0001000000004000800084008000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000080a0000000a0001000000004000800084008000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000080a0000000a0001000000004000800084008000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 75, 86, 91, 107, 122, 156, 173, 175, 205, 207, 215, 234, 242] 0x404000080a0000000a0001000000004000800084008000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
