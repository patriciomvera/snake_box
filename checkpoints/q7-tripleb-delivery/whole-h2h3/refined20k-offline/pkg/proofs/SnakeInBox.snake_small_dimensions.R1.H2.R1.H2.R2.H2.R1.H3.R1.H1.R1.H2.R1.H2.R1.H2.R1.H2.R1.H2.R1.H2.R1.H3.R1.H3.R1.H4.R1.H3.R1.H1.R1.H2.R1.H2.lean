import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19e334658c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2e45a895) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13625449883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba3546685d)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x85)) (.fork (leaf 0x15a2ac4682d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb8569236)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0x122894))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17e2844f81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14622c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde19c17827)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea394718c5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1f63cc758e3)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f22e45a899) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xea1cc32855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xc157b2f4)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d63346588b)) (.fork (leaf 0x1ce1a433847) (leaf 0x121812))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c43786d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1161a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c668cb)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a432849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10e18d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xee1cc33863)) (.fork (leaf 0x1722dc54839) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12c828))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5d03a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xbd5732e4)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20230440841)) (.fork (leaf 0x16e29c4b837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3b472865)) (.fork (leaf 0x16e27c4b893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xb4561234)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x116a2b)) (.fork (leaf 0x11518f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc33837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10d19b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc4d82302)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e3346584b)) (.fork (leaf 0x1ce1bc34867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3985b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2644a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1da394668c5)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d21a433829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f89d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722dc5a839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x4f01e)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xba56d236)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1622b41882d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1762b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xb255d2b8)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be35c6785f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x110619268))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2ec5589b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c69897)) (.fork (leaf 0xfa1d432855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc357f23c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 0 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc33847) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae35469853)) (.fork (leaf 0xf61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10614b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6789f)) (.fork (leaf 0x13e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x79072)) (.fork (leaf 0x1622bc48831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xbf57723a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3746684d)) (.fork (leaf 0xd219c32849) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xde19c27847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35469855)) (.fork (leaf 0xf61cc31833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e470881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb6565234)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1111a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x202384688a1)) (.fork (leaf 0x1a224447889) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc6d8623e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422744681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x1722d452895) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112a23)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d6394718c3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14227c4e899) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x87)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb956b236)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1ce19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x620bc1682b)) (.fork (leaf 0x1722dc53897) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ea1b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13e2644b893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xb155b2b4)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1111f5)) (.fork (leaf 0x15629451883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17627c4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd219422825) (leaf 0x11e88c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc678af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b235464859)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1f63ac6d8cb)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6588f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11218d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4c839) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x6a054)) (.fork (leaf 0x1622bc56831) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11d80a)) (leaf 0x10e1c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1da3446684d)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1922a444809) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xda19426845)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5582b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb5563234)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846e8a1)) (.fork (leaf 0x14224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11f88e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d6334658c3)) (.fork (leaf 0xee1a433827) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1161ed)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1ec3985b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234466891)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1101a7) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x16a2744a893) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1de39c678c7)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1141dd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x133836))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x5a034)) (.fork (leaf 0x15e29c4782f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125643274))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xbc5712e0)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a23346284d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e25c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc4b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb355f2bc)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x11018f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc39867) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xc3d802fe)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2844f897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1d439833) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x16a2744a815) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1d439865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x610a212422843084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc05792f0)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc29833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x13225c4a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11b806)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a224446889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822f45d89d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xda1341680d)) (.fork (leaf 0x1e62ec59893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13a26c4a81d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc758730c)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c668cb)) (.fork (leaf 0xee1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e434859) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13625c49883) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235462855)) (.fork (leaf 0xe618c29833) (leaf 0x12b826))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7)) (.fork (leaf 0x17a2b45288d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8d6a236)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da374668cb)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2e45b837) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x111195) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1c22844e821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x134838))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d44c839) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be3646b897)) (.fork (leaf 0x1ea1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11e80c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15229c52889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d639c71863)) (.fork (leaf 0x16a25449815) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1da3ac668cb)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10f18d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45b899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x6604c)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x126645274))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6)) (leaf 0x3883906a0cc19031442044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba15426845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb4d62234)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023846e8d1)) (.fork (leaf 0x12223c46889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5589b) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744d895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11f80e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1a433847) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ea2f45a895) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2644a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1be35c678c7)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19a2744680d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x5702e)) (.fork (leaf 0x17e2bc5382f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbbd702de)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2dc53837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x138840))) (.fork (.fork (leaf 0x10815f) (leaf 0xb2d5e2ba)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10d18f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459833) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc357f2fc)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc37867) (leaf 0xced96242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4d81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1d439853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1da3ac728e3)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744c821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822e45a839) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b454831) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xbfd782ee)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23746689d)) (.fork (leaf 0x13623c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x102159) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6d66234)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224446889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ba2744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xc758723e)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e3346588b)) (.fork (leaf 0xde1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d6394718a3)) (.fork (leaf 0x13a2644a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ba354668c5)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d21a433849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2b44888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722844c889) (leaf 0x13a844))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb9d6c236)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba344668c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x114a27)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x110a1f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c62865)) (.fork (leaf 0x16e2644b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15629c51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d432855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc2d7e23c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1b235c6a8d3)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x11318d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x6b056)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11d88a)) (leaf 0x1151c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23344684d)) (.fork (leaf 0xf21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1942a845)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61dc39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5d64234)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846c8d1)) (.fork (leaf 0x16224447889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1f62ec5589b) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc658523e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0x128820))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1111a7) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x5b036)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xbcd722e2)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e635c69893)) (.fork (leaf 0xf61dc39833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11a804)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x11218f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc39837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc4581300)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xee19c23827) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2e45b897) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439833) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d2394718a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1378be))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x105147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227448821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d454839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xfa1d439855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1762744d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc0d7a2f2)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 4 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21a433849) (leaf 0x124818))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422644b889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb7d68236)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1f63ac5d8ab)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x106a0b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc7d8830e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 6 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x58c0ed41c1915a06c20b7c1c1159505860b0816f03b50e0e438887315c90de63f2886286c30fec59b83fc86bf21945c8886286bb1aac5684357916606c21a7c5bb15ad0d362678ad884f709ec13b81ac8697076c18c87df10d502160428ad4850f0fdc1ff808f087206d213fc28704fd0d2653b8732868f0574213434595ae1fa4479434383762b2a1a0c75706310cee4338b8d10d50ce652a831c863726544cb81b0863321d443781da862f207450c8862862b2b4c2a3887510850c463088ac6861f13d4265430d929e257457242fb870a0dac17cc30b061a06b2179c615158d09fe13f81ac85e313d427b873885d7044c08a81b485cf139438842e186060bfc0d642df8102035a16cc281049d0b5e563838f010a035a16ac309060e06b2017c2dd05c606d2013c1e100f601fc0da8027005e043a168cf6d1ef9092e1258dc4859f092c6e142cb84963702164c24b1b7d0b1e1258dbc83fb07f466e42c583fa336a161c1fd19b10b060fe8cd6857f07f466a4205840a333a15dc20519990ace1028cca8563081466442ab840a331a104c20919610a9e1048cae854b082465642a1841232aa14dc209195109d60058ca084e708a462442718452311a137c229188909b61148c4284d7083461342198432305a134c2191829087e10f8c088457087c603420797f208ac1038bea84cf08ac5f3426595821f4a131cac50d150986562856884bb2b042a7425b95821532128cac304b5093e1be836a849736e40008dba84731d043a187450e8e076c446888f15c908c60db8aca845f020403d42219332266c0d8402995a60abc01482b6842f307c610820f8b3a2b32104cca503c6329a102ccc3198a057e344815f159508066598b1d196907f666881ed19a507ee2ef8ad081eb32446478c63162e3192072c0e518f5002e0058c8b18f604c400582270452322c07a8c391892316c0058229041a322c07a8c8d18e231cc6318c6518ae311c1178c368263313458a8c4e81eb31ec6178b0b1861002e11880f50452312c1138c3d044230b410c8c1d026207f41008205041207ec0058f7b1ef22eb2005c00b177507ee0fd8bc88413083c5e9420584122f82100c20517e107f60fe8c008263085c60740f58452089c1068219043e317c6308c4d189e312461c8c3b185e30a460b8c0901ea081c1008be917d62f945ec813117ad03d65fc8bf301e908c61148227041a31d463b8c6318ca08b462d8c49187608be6138c1f160e3082116cc6518c631345888c4e845708ac5ea81dd17ad08ae1008bd8845330fc0f28c40844f08341108c2a841b089c114820d040e08045fd8bfd17ea2fa45f58be517b204745eb4229843e302a113c21918310886110821f042e3032110c2191835087e60180031809086660881e11825085e0fe820d17fd07f610281fd17dd0816104820517bd0826107820917a1083e10782171ef23ddc5d5421780162ee2107c1fb178d08360fe820717d907f610281fd17b908161048205179d0826104820d1eee3dd45d4420d80162eda104c1fb1789081e0fe820117b507f610281fd1799081610282071eea3dcc5d3420780162ed2102c1fb178508060fe8bcb040208147b88f6f174508160058bb0840307ec5df41fd83fa08047b98f71174908060058bb283fb2f040fdcac31779002e55f8bae801300245ac800a83f300245ab800a83ef00245aa800a83eb00245a9800a83e300245a5800a800f0024598800a800b001457a800683db0014579800683cb0014578800680070014577800680030004576800283c70004575800283c30004574800283bb0004573800283b72b145608ae0836b2b0c55f8ade83632b045628adc835b2afc5618ada833f002c55b8008833b2aa4005419b9456002a0cbca29001506564b9800a831f1fec003418b8fee001a0c2c7f5000d05fe3da800282e71ebc00541718d3e001a0b7c69b000d05b634c800682d71a5c00341698d2a001a0b3c693000d0596333800282c7172c00341618b8e001a0adc5c3000d05562e08006829f160c00141458afa001a0a0c579000d04fe2ba8006827b15cc003413b8a7e000a09cc53d000504de29d8002826314e4001411d8a6e000a083c0070a6a001207fc0070a66001207ec0070a62001207dc0070a5a0012076c0070a560012075c0030a520002074c0030a4e0002070c0030a460002068c0030a420002067c0030a3e0002066c5050011032e28180088193125400440c787660022062c3b10011030e1d78008817f09d400240a384e60012050c2710009027e1378004813b09b4002409b84d2001204cc2670009025e1318004812b08bc000409382e60012048c1710009023e0b6800480f305ac002407782d2001203ac167000901ce0b2800480e3058c002406f82820002035c13f000101a609e800080cf028c002406581420012031c09f0009018604e800480bf026c002405d812e001202dc093000901660488004808f01dc000404580ea0002021c073000100e60388000806701bc000402f80d20012015c067000900a60328004804f017c002402580ba0012011c05b000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xac41508cb8845713f4671421784da139410b82690456099c28d44d392d22b5a261c00110261f9c3dd430f949e295418783fe874b0e9448c836e8287078c1de8147028511de18584c280f70784053808d00f50fbe56c84e107dd08f621d84768467000411e83bb04650e5e4ad896901560dc2004c009072d05d60f6843b02a607140a48174899f2b642698b49099d0f961f2810c814b079405244cb89962b6226ac4d515b1162e38a8acc8b0f1c4c56645858e322b322c1c0070f650c7618e8ad48a2f00043dd41f983f2145a06dc0db158d16063068ac68aff182c563457d8c1e2b1a2bdc77915a115e647e8ad684c7057c1314577800208ca2bac84715a515ce4228ad28ad3078c0a1431f863e2b52190c32115a90c961928ad4876b07c41da432386462b522b3c1e100f5037e06f8ac681af035c56340d981b22b1a06ec0dd158d0abe1578ad28acb077401641bd837a2b2a156c2ad15a5125e0f6817483eb07d424b41b983722b2a036c00300d90ade15b8ad2856b0ad4569455b907a2b4a2acc83f15a5155e0fc8aac8aa3210c569454f91f22b5a2a6c8f315ad151e51d8ad88a8728fc56c454180122aca299ca3715b114763888acc899b290456c4443947a2b6221fca3915b10a962668ad884df07842c2421f80121472098c43f08862b8a056c2a5015a32646488c8f026202b464c80f5191e324464d864d18f631fc634821f189a07ec6274131958e046a056c53304de31ec09885410a6602b410f8c6b18a209b4272821704d208ac28d826717c62bec5f245418a662b1c6328c69015a087a098cc6318d204c410f40ad989a02b4627453f9cfe1164740429195a22dec3bc428b85160a440d6453d816e02d40d6453b959605440e2816e8a73344436a8d1287870f0c0d64537958e02ac08c80d88a37146c5fb426f84de320a1d4c3a91e8114d61d48f3e8a6709bc6424217842e308a272c4e5186514c64208ad285cb38ac1728e2c8a5f358c3a48d648a5b2b343a1866f0e31059e56687430e32059c39d452b959a2b9413587470e2914a6422854b007e2b1a002c0050369149e6cf82011b3914966b88d631aca2cba291ce2b10ee38b206acac701ae2c3406a452182ba10ba28fc2470639121617c84d6861f091c56a41bf837e2b2a13ac2010f2e2b2c2448055046109c60ac8797159509ae5258a4715c908b62c9858d15aa2b1c1c080d684530dbc59e8368844f0c3c56c4225848e13841fb420d8b6e0d22104c48502f61172102caa50aa1080656882250f3e2b2a0fec33115a9039635d86bd0361038e566871916e21c5205cc6810e861cda005c2010a3e07f4102821919820824138826b0016083411382291942323c6518c4d045a038c6278c4d1922323c60f8c21017217cc56340e3984e30ec0728c4d191e30bc07140e5989230dc6238c5d18e20394643426b84d6315c13a80f518d909c613a80f504e231c4644800b1945147e27e8ce8840333ec67c851f040233aa28fc219197a0aec16282a789fa339a10cc2a70a3e09bc644821904e231ca28fcc9f04de320c63d8c9d19222c64647426f843231bc636822d043f081c6294219840e09ac62c420784de147c2908219043e146c1034521842e309228fc4e51869146e5f9805717e914666d580071b5914566f280051bcd141e6f985071be60a146fa450795a620246fa45059d5e0e9475845039e2211c478945019eba07e47af42739eca00247b3427184d6317413984e5044e30e2135c2710a02085c135450189ca30da10bcc1f1842085c0428ac689fb337c35f8ad089f72b5c6eb87ef1bb113e61db828689ef1a1c3cb873a89e3054c0e281be89df2b2c0e4804906851396617834f1861138e6478c910cbe196c0ed41bb9c4a38e471d8e2b1c5a387c5a18e16836f2b2c0db8073037513460ed81e5036913263a287430631130e2c68593158e2b542708381047e0c7225ec717159912d643b8ad28967205c40e836a896312a43ac8382895b1c3c56644a98eba1d8418c44a785fa0bd40da44a596fa27d224ec4d115b1126e56c8a73131a28da24ac985130e06c2249c805070a2b4a248c64703b5028e56982b700520ffc1fb80a3011e06d2247c7810f0a2b1c01e80d88907184c5634481902a206c0d840578ace015c565447d887210ec0da409380ea024c216447b89d609344db83f888e311c45028ad288ef05241b04475887605241fe446788622c84215446392a22584572445f8cc2198c5724357916a0d5a1d4c3a915a9116e56887990dea1de222cc913121e076a22acb1f0379112e3a98ae48867070451b442591ee2b5a210c991131e06c220ec80d107d105e68b8d2c882b258c490440d8b561ce2203cad714e622b43f488fd16ca23da202c3b90765100e47e8b6711f50fce565816f16420d0a1f4c88907d10fc679281f51e4d0fbe1df84d487d3192c4bd43af95ae1fb453983ae87cf087408743e5961204221f1c36d168a0da21efce4f1cc90f6e75d81f11d790f4e7a383d287b32d1c26943d7877e13321eacad10bba2a7c3bc41f783ee3d421e9c1f71e9d0eb61d68ad4879729bc5338ae48767138426a43b18b9e16121d7c1c111e50eb61908b3706450eae779843d1de90ea679d84eb1e790e86569883f172220f20fbcf4b03ee3d321cec6fd0df606c20e0c8af03810e5e5488ab2870f) (ReplayFast.packedGroup 6 0x8aa38ac04306391c4e041863c8e230b4401f82168e1f382c70f41cd9a220734689470d836a18f401b81a8885710ac59c842e8e0f0a9c16247059a723502381cd630eaa359237fc73902d61cca004ca1d00111bde2458aca8de30a3c14481ac8ddf269428e46ed90ce2e2c43446df8aba219a36dcee30756184c7758efb0d4d1b666e3824d1b911b5e23e842c872b3a8c1ca8ea48d3f10dc34f46d58af205542a6420d94ee16dc106816b0e71151e2218ba10a8d1b0e3a086c28d931d0c33a46c588f22b8a361c74715c91b0673b8e8a80fb01f42b346bf9d163a6a029c0530ca5063e56b87df0af2063c43646b78632076c35ac7df10d91ac61c0836a8d5f3bac77d46ad8fda286443641fd83fa06d2354cf1b09163c72353c5a90a0a07dc2dc82a707a60b12352c13103691a7e21a8ae28d3b1f943e289850a2d1a6e3a281da8d330dbc59f836a8d2f1d1439c4695886a11e421746938e8a16bc39c468f8b1a09ba346c67d0e861cea345c17102da1cea0a2c559028a15d2344c46504111a0e2d9826e89d713ac56a467b83ce07a411840b1815e02c40d6424984922b5233cca1113ee27d233bc1d903ae18c233ac6810e7519ce50e85408cdf2844335c9f913e90f0e27083c28353068c58d81a88c570c643a7862a8cd30ef41dd81ac87a326741e88ad88ccf076c18c87e110d9161e33885868ccb1f1428b46638b561d1432ec73d16ea1ce232cc4eb09c2110a32bc9c91396076a2b6c20f158d1156565845506850f0e275843e87830f041e1426595aa2b4c1248a0b04ca15b45064655847615da329c031016205e42b24405880a2b62328c1d903ae06b2327cad3006a18ea325c23f0aed19263ca877b0af5190610a857a82af055c2b4463f879e0f340d6463d838a07240da463b95a6091c23782ae8c73138426b4637807607240d246358bc209ba1cac39515a918c61498295035918ae1c1874b063118a64c486278fca145a310c62107222b52310c93315a5187e3508ad081bf2b1c06f8b0501b1187604180da8c373b5477442c99d963a9c16445bf9d063a522d1ce591ce9168672c8e6e8b3f38c4723426984d2386a2cece071c3514667038e208a0f1464283459b9ad235f22cccd691b05165e15f8d528b2734f46a945919a7a356213dc27b1a5900b60168d088b1f33bc6844571805a340a293ccef1a05145627d85a31d0913ee27d85a11ce113ee27d859f1cb513ee163859d1c910b1e15885271c650ac613485151c3909a627d826905620b1c6e744fb89f63822134c4fd04d2166c6ca44fd89fa16646bf44fd89a2165c6b544d1857e164c6aa42bf857e164469f42bf84f6163c697429b80021f9c43688290f7509ee11784fd1a3108be01682bf1a0907760f0801105aa08ba016c2ab053633c2007c00f001a0774028827b00590fa649d81f107d10bd617e887d110e0bd426843b1915e16340f086ef0b660ec22b6c9710fad140e4b885708a032a1453244ff950a1a3a1f8caa70ad9097e27f825e840f081c2df422b840e31fc1158503192d0aae10382ab0a0232021d4c3f1075116ee1f885ba8b5316a42dd46199de23c0230bceef1e0118567788efe8c273bbc77f46119da23b82307ced11dbd183674f82ce8c1739f474846079cf63a42302ce7d1d1d180e73d8e8e8be3393c73345ef9c4e38f22efce291c79176e7138e3e8b9f38a471f45cd8586384a125cd890495172e6c5824a8b9335846ba45c79abe35d22e2cd611aed170e69a8d488017002c69245c18016348a2dfcc7f0555081e2df820718a916fe6288c6a84e73d5413942c59ea609ca15dcf551eb10a9e7a98f58815b02b46864267815a342a005c0ad0016343a10cc26719e502b62df82a7058a0aec0568219197d16fe1338cf68b7b099c67a42739eae09ca0fbcf4903ed0ea679c83a88b773cdc1d445359e6a14d22dccf330a690fc678783f08b533c341f8451b9e16146a282cf090a35139678284e4859f3ab416742cb9d560b2a1edcea907b6141475a43db87b63b022d1ce6d0b43395c2cfce450b3b38bc293ce190a2b13ec70242c39baa0b0a160cdd305810ace6e882b28a0f373415844fb858e141c28a8dcb09f6376a28ac5151bd1141e2838df68497366c12542a19b320a82136cd9704d914666c98268858f166c16385191b22149c6d045198a3236ba2cdcd7b0b33359c2cbcd510b2734ec2c8cd2b0b1f345427ecd01057f0a6c67642ab992a08aa14dc50309fa0afc1558cb719260a6a27ec4fd19c1140e63e850198a2319a10bcbe5042d0b465f1821684e70b4413985011ec509ce1398f6a85a30b4428185011ec1140e1398f6887e30fc479185031e310fc61f88f2c8a37146c79085031e2d146e1f88f2a89cb139478f85031e2913961f88f28859f0b3c2828eb8859f0f6c76242cb8596141475b42cb87b63b0a164c2c90a0a3aca164c3db1d7d0b0e16182c909f6378a164c5151be10b0e2838dfe85830b0416184fb1bc10b0e28a8dee8583141c6fe42b385660b0427d8dde858314546f642b38a0e37ea158c2b1056613ec6ee42b38a2a37aa158c5071bf1092e12582b10a4e36a2158c5191b6d0a8616782a10a4e369a150c5191b6909b6165826d0a4e3692136c5191b6509a616482690a4e368a134c5191b61099e13382c3015a32ec159426789fa3392115c22b0582))) (q (ReplayFast.packedGroup 6 0xb2e74e82ca8def2b5c54142ff944a1bda10acacd0f220854563424981d6266424086db0492145a06cc28905fe1d2a054c78101b1014605480508307060c3d945878b0e2b3234ec80d0d3919263248ad08c5322b431443b3931a2b644c983b28a4313d429045298a522b4a0eec00d03b922ae2758a62912f013c44b4277879a09da2f1c8a90bc51a9643e84a7110e1a922d3c6e10b12169c137400992ca0022410c6e70b4a162431a458f8b7a163a30ec61d158d042e045810a903f208440f81b0914729cc266418594060612450ca770885100e2018ad6913f3a6c16548258dc6209244ec3c5078e06b2142cacd050a14720fdc39f06e902ce05981fb158d226e0858aff02190e561ca860e9133380c7054897815205e43ac4895845e09ec20b81cd19f922364468ad49127042c580810e91233a1c447c7cb1d2e0f6a446ce7f066e3a02090cc91191e048235fce770d7e0b2a442c52315a5220e7158b431c5916fe2df82c891032b4440f80e490f717ac2f484208d6b256c35a4879900a11c44fa43178fda0c5a404c11b0cb62b1a3dac73916e61cda347c6e10b6a1a3a2ebc5d70b1a1b8418344ad8f6a2b1a142cb81095904d6142880915a504be34f812f026a11f2432c0a103691f4e6a6852f1aae35b23c6cac718ca1f4a278c4f115951be602d863c884f088440f85168137109c04d842e8a5b2b343c6852c869316d437c834890bf229445481b0860f22a42da826e84eb09c413a4277860e08ec13b87308263045c08c813105d514966b985251a9a355a38bc23b05711c0e38b870303b521566b1875f1ac90e1e37f8739070e10923f5c31b0fd5147e310893115a6147c56a484d814e02a40d648498f923b6a2abc783140e155a423cb330641211623f8426908717ac2f481b090832b54122856c907f0d3c2a6483d8c420c82416c95b0a9920ae37a882594ee290a2b6cad5064a2c1418f43e58f321cca025c04b07c90216042856c904711a40d0481d8dea29d4521481b8dd22b320d0c03d0341201e3f485168fff2b2c024821b02dd1ff65278a428ff71d940ed47f9959606f457f81be8bdb17b43c287b48fef202c33247f58f0217b43c280d88fe7087411847f192fe1fae5398a428fbb25fc3ee47e7852215ec100816e8f0b177408a8ac681b32b1c3c2803701b11dfe0a581a48d4f1dfc3c281a287ab0f54353820106851f8e0a4843b0801016e084805b02090b6628882d88fbb29cc0e08a428c8b385c71a8e370a46380c2ce45e38bc61a0a0eaca750a65074e6888d1303a607540da44918c8a12423ecc24706711f5e08b811915c51f5605f81b487af2b6427083d68ed73b8c30985a903ee0b447758efb0a0a16e41e98a9d0ed51f4e15587608fa30b8435847cf9596054c0e281bc8d4b07b40ed4073884e10c403986a48e2324ec4a38ae48493092456946db849a1e2428b46a795a2177454f829084331aa467f8acb19d6073410c8d071a350b4616886da8c1b0b443534395872a1832164c711072a0b22272c2d109c90f6e1ca83da8b7b1aa42de45078db2141a159c6d905650b0636c82c08b9b1b642e642678d52099a3e6c6a9043100b610b86a9005902b635480ac85631aa436c8217056109a610b86a90db209a22cbc6a9042e165a268c6a9042e134227dc2170db21aa427d42c7842e1aa436c82c71c8d15c610b86a90ae113f6354821709f909ee354821704f508be3548217045d0aae3548217055503d6354821701e90afe3548217057e35622e1c00b0b8516a616885a887530b441d445bb85a216ea28dc2d10a35141616885048c231c44308460f8e22183a165c39505950b3e1ca8ea1059d1f2e3888ecc8f931c4476747c78baa17640d847c3928e155a126c24d15a91efe2ea85d904411eee4fb89fb15c91d7e3b1875f03b51ee656686dd0f6f1d1407147b581ba2bdc06d47b388fe056411847b1813a06d23d7c27d050606b23d6cad90dea29dc29947ab95ae29dc2d784248f532b541c083ac8c9b32443268c8e8f47256c49042e585ca387c7008e0a8f3f0b4477687210c3216ec282879d83ee16e41e9876a8f171cd45c087328f13200440381b08f0f144c56c8a9b15a11de64fe89f48b831dfc566400b8d52170400581cd19f9002e133800a8e233b1c1e88ec88d5332cc0a58cb485a33c743548754842f1de410b8711158e152c168477995a60b4402082168db31b6456a43959d4a3a8c1ca877587222b1a3b5cf5b04e51da653a898d1485122e245847f13e91d963de87dd0a2d1d86648811b191d014602887588ebb2a644c18a428eb729dc54184d48a8f2b6445385468eb300c42b2454795b229dc2a3420f841e0c8a34bcb5f0af916ae2d586968b0f1d4c5af85868eaf11fc22e4755943e2b2a2c3cacd0e86161a3a9cacd0e8619c425e475193e227b4299474f8fda270a39fc73f15960574435886d00ae122c118474b847e1cc239fca1f0ac6218a0c2c531030a1562398c2590aed0e4656a894907222b4a397c0bf066e06d2396cad30632076c3e585748e5329d436442e985d206d226bc4f509ad0226044807c801329c400441558a9a063c2bc815503b51c9e56b8a770e4b16dc2a6472187563bea38fc2fd05591c767738ef88e33057c39d47179ac61d446b2440d89d207e2115ce5d1ce63a1a103c3190992103207ac20701ea) (q (ReplayFast.packedGroup 6 0x25ba4c9c52f1ad926461c282b88f2b0df41b8478f951628043c787c28457227c71a82cf04560b423b5c6031cee1daa383c1f70e0d049e6488127191d14d64c1877887a70ea427281f70a6a0aec1e9827289bb0ffc58d83f887131e544bc41f988da13741c4821303f1262e1e3889d0de2194a4c4c03d08de0e143d782b892f717742cd497996fe15ea2cdcb7f12c5141e2cd850682af05dc0ab4977843a0412115c9330456223a06bc04301ad25d644f88490f3d25ce1ed8eea92e3051c0d6426180ae09822cdc94d0b3525661fd8b4f07e91aa67158e2d110e1aa2441cceb159633fc0e689588c8b24cc441864492df387c4ae496d95360bfc4c188050ef125ae24a8906826704cc097476b9d160e5444f88490ed525a66c282a0888f3bcc2238ef492c71b743c0857a92c3346c495495d9c6a24ca4acc527082d254672e8e72920f2dfc4fa4497900a241a228c4511de903360668496929f105c6a1494d882e164a383c707129713944a4c53507a525162c988f69287223c7058e871c3e39cc4a0ce35126639721e5c3cb148524fe3598ad092732124798893884db3604136493d882e350c6ab49399dd63bec493c5050f390ad615a8ad2856f25f43bc42b5856e2bf415a46af88e227d227ec4fd0a0d114e30988490d5e1832228c45108a606d2484c5450a61241e4be8a1916fe1de235ac87d0d69154e3bd858a8953225c17c415783ae055a1a0c4a906810fc61f88552920301a41fb459f8b3a167a157cad3070a0aba470c481124d0f5e56c830107ad22565688a9b05210da61ff83fb09d60da23d9c6ab15a1172630988490b9116e61d485350b7115064b585408b933bac76b8efb1dce17243ce46678cce076a134c2690b3d1b664348b5d10d91aa643e81da89b32b6426c84ed09a916e60fb83d30e0d14562dc83d285a324241ed82d0859324044708894842f241c47089010f660b2436c82170d52145474a476b92121daa3cfc9090f3d24de48482d08c1b2424306459f920e167a2f8c9070be10f7e48383de805b2384016426991c22404134459791c224042cb44d191c2240426844fb920e240447087b309f515c6470857089fb238448084fc84f72384480827a81eb238407a44179202105a15fc90111c20afa2e1c9010b85002e480800b1a6a352a0fbc90903ed0f4e48483d29267241c725492d920234ca495c9011a611f864838e4c8ccf1f843338b5d10d124a64b3855d0d6d249e4b3856110c512c602b86ec868312c41a0838292332b6426a8b2d05491a6e1b5837396260dca2b4c7430d3500d60a38568801f00d405b800e922f00d42b2436982961472163c53d06d10ac6480890711c20ac42cf890f058d1e7648485bb0f3916660038ae2834327f4569847113fe06821f6c90111c215c40e68416805716641364023804600ac1f943eb87d60fb418e491595a611bc156490f9106385a484cf430dee3d12483ce4115aa0c1472145259aba1492482c47d00b60e641d1869e82c32b344378875063216540b08310888708042bd43c389c22b6427583c3173e110a188c31116b60bca481c0b3073e0f8a35cc6b902fa2b2a0b0c51d02c2162a0abc14702ad240669386eb1a5123f656c84e106020a9247dc38511c923e64248eea9033204c40c81b091ef166c28348f5848e13841ff48f3958e020c1c784ac91e30dc45a0836e91cf0e7c055836c91cb0e7c0558370845f238463d8761045d238e0d8885f0a2d1e3624086ec85572384155878c91c331340598c4e8dd71bac56848dd8e96388a1ebc4e1077e0f5c59684d490230e04055836e8dcb203440881b08c9b1b9437381b085570aac07a864d18f5236e0da8245050d236656381150e09235e56887810521235636188d382961612468ce2b094e38b2467c26d1ada3602352ce2b0d4a38b2266c4cd0a6523361dc82249197052421d83f49193051c1fb4061863a0184192426d8f6609b2283c7b30a0d0a863d982a08b971ecc2e5424b8f66092a158c7b3056109a63d98268858f1ecc16348c789c20ee41ff44cd97061332462c98d0e2728644fa44b3900a2b4c180837d0965159605b804f0ac90906192832104821c4a461c4db09be22c2460c4df03f11c16563803701bd11266b885250a5e1c12223c447089206d23afc75f1599221e71588871c59023e04783fe917f085428e481d953e20720c0c2ff14320602449c08b112522f62f480e4917712240c048b995b21f2429948b789d613842a147b39b1e08546c640ad8f6602b44268d06815b02b468f484d9a22344c67f8b2b19f920f6779843d1de91886288834786021ac204bc09701320c8a04fc0bf013e0c8a04ec621107a027418e42df958e06b405882de84ab09542bb418189ea0d1a028c18100a1077642681dc8dd71bac56648b58bc217940d848b18396071c571439d93060e74521402995a60df412380288c2333ac2c78d1b1a3a073467e85268adf09e4308434595ae22b41a244ff8ade13fc13147ef8fde2b5a3e5c7ed15ad1f264588ad68c230df41b945c99df2146a2e2c5c90b8a358c6b28d5b165e35320adc57d02b61602307c5e10bca0882167c2cf0c210ace167860e84db09b4159426784ce347a3d9c0ad1a4118463e4861087b71f2476e42c387b63a0c74c42c185821b641618e148f230b04708474b8582383a1edc3db0f95) (ReplayFast.packedGroup 6 0x2b0e77d8eeb1092227c560c9af1d1915f62758a4f12310bce179857d010a0e2c18e4abf93fa129246bcad10ba2235a55ec9610a72184255dcac701b6025c1754ab9921a24445724a519dc60f6c7758a50956f1f144034217842e3952218c431036908d611a8254848706d412182869327264c1364a5395ae256c201461b9292186c52984e4956b20fc087437992b60de2559ce89111d170604285c10a391ff637487fc912708744494ab1810a0c72557c23f07ed2ab656581b50c7a01d43fc4aab89de130e565863d036a054c3fc435782ba08740ff41a58bd617a418d81b106ae130a038c07103492aa636a8318954f2b1c0e2863d05d60a2e04184ac80a30a2c0284aa5838a05440df407d810e01f2550c46511912a7604084ac814701840514a9184021902546ca4f15192a3e1358a42951b229c3f84a5d95a21dec3c9857a911718f43fc488994ba2b62206c393081908e644588890471211e56a8847063d2a2e2de8acb19fe341c5244a899a823574224405980b2017418f4a8792b6205c3f68862950b019c02f831e864f091c1934993855616f468389611a860afc4c98acc8deb3bec28286f495070e040fd4a1b8dce09ba4bbcacb037e026c31e420d8f320832046c08d12ed0e661d1839911612116122863c8f3b31ec3b085708e9b1d3431547759c02286a37ac5bb0f3a145438182a685db0bb40fa438b87161dd2317c3c91089153e56b895f0a9d07561a7862f020901e656c86f503a901c603880790ff12a0637a853294f32b6454c88a7093529964028a1914c929be0e4804d08a929963f6896710c511b62378a6515a51036236840c94cf0c0445c4a65900a11c423288c494c711f434f80490436048c0844a61851a240a409c813108529467718ed91dce3bf452845cb9dc6172a52fcee31db23b9c77e85bb054e145438e851a91171b0c445823894bb13d41a6443188fa095c21846cb87221a6a174c2ef05d1023e04783f68d170804365421f8446087a16eca7b0a810b6e12b82dd05b5014602881ac82e305c439e868a86d702c41b548a195b21bd44504a598fde1c9a52ac53d06e1073e0e78ae294a70eac77c4a518f3a146c38ecee307561c72526c07701221fe2365c15f0d9608c2524c1cd12c11cd639a873717092916551881f124116ce2d9854c93930c6c40341b7836e2722449c113112510ae0a9843b08550b1e1cf82c6948301541cf887705b527ae4c1882a910f34dc6a089eb15991c0e2898a9b15b1042e089810a872f0e143d783968bb7385c2f785db1c5638b44438e2310fa1d2c38182a19ada0a82342c0f5055631ec2278c6486e729fc34242a994820a7c154837294830a7c154836a947f266407249d78e96275a1f8c3f104c10b1607d8671058928f64fe8805120d28ee2e8859a82231f5c571821b022128e63c9873a946f16dc39c4a2d87061b62117cac718ca08ba515c019002e006c3864a299c7217c229ac8050a69289e47b852f1599288e5668597144528962918e02944714bc47b48bf83521dfc45f4a1b9c2e148c2cf4a15870a1a6a506c7c70b350dee1bd839906dd1f4e6a087d28a9f16dc2a7485585c22152185c289061525166a6894484e7021414241f783ee09ca505c54f17161092052c0830149157e18c855e8cfb1e5c36e867c932300f44c844158bce1052504ce87059507ee05581fa940b1e44711407b83b201ea2afc55f10d11a3610988c08cfb19f43a1868c8e7b2d9c39e49ef8a7a07ea22fcc9108be323a4f5c59113250b1636e85690e350a9e15382c493cb1dfc28e468d8e7a2d9c34649e38fa609b24edcb510549031e0638ae293b303d429349d79c46275671c892c939f39a42d04933860221561be869a895302ac254836a8b3b257449988870b3a215447b4945959a34dc2978944939b38043f0492794fa15023f0c5190a4625721e9cef907a519ce53e86728ebb084434f473194ee1d722e5c3db1dd60eac77d8619124d08a617c822886170c2c398424195aa0e3c12041dd8022004c0ee442781c203a421342c18b960b02125c24b058117362e585cc8577092c2e641f783ee0aea153c1f7054d17c63f085f0933b1f84731492d8fc23982133c267125902b6056892c8543361c150492b9a3a24aa0b0c161158d0e7654d839c92f725ec568496392c62b422cdc59b15a1240e2ee89028bdb17742f68ac6849303a412446db81d203ac36d4979876e05ec2328756852f04d414b444f933a2b420abc3c702ad07e628481f8888725e4568431186222b1a1ddc0b3088503661dd80d88307060c56542518fde0942036c037022a0724024806c889b113422782ea93970c04408404b822a012a342c68507c915de18083810d310f962db83e484a7094c2bb49c985d6042248bc283122d27160eb81d90f5d1c7e01d871e937f05e40bb81ac91f709e41c288fb1692239a48bc179122d11462288ef2937b35e4136402b9ada00aa4dac3010f2926be7348e72849f0c04127455b8ae62e4c2ad49ad900a1bb24d5c89d054926964ad86ac91c31fb4470499f827206c23d2c89d1231105e20b85908adf0c042b745b98a0a13942dc468794fe16dc3d286870f15069e0d38af70349086610c892a8c23184449549339c6e24ca4b5c9fd0d761af4372896a933b17443cc8962932f26d44d48906926f212449b49959c16)))) (q (q (ReplayFast.packedGroup 6 0x173c2ef890f1c452d663788a828eb334dc54445278556149a321c30116a90db65ac8acc85f716dc4b3864282030e1405582fb06da04043ac4b5996b20aac63280f518f61bac5b48ad10ba2244a5b4cb59055631943c08ad096b318445688b590d66220a315c6eb0a2615ea225c5090a1a2b8a0cfc87310e2067c225862a92132424569472d95a61d0c264872c96cf0a4c14a80c88453245c1144b65900a1ada593cb2515a90e362ee896286472b54041832b071a0c8a484c3190e5b242439649bd860210123f9cacb02ba1fca37cc37310bd14a659385288347018418e863d01a6068a064c0c9137906be0d786f8819319440644b639a0e25825b0c7af16bf0e141b54b5b9af225a25acc8871af209b25abc79b0d852d563788ade964b007c010801b09c22bea4e9c1311135036e563811b01b52746569809108de23243d7495795b22a6c4ab454989c22b6456686e3131a2cc20c2cad30a920612489cad10f32110a3edce5d12262d523e0c7db0f82238a4b7cd5b1ae125164e889d315c9167670b852312dd164e7058d4d159a34dc4a285930a322c942ce40cf819e2b343c0864d0b1a19c428e4b558d4a2572248c49106212d4e50c8817120d0ade40782b6969f05440e28b02969b1bdc2a6433b8aba0cea451c8a315b10c463c083108b3339fc740832d0b322ae25a5c1b10f8a28325a3c7e11cb92d160a0886c93d72a6c4f547b98f021ee25a1c5d701c92cfe3cc85b70dfd2cf656580550b672b2c0ac84890461094e45485b2846f08dc1294b399cfe0cb47404a7b80ae0bfc36982308a8329ec3d08a170a812c4e5898ad8966f2ae474043f582920fd2188c595062107460e88ae2966b09ac0534b33933608840e08682966313ac27080a681232b4c1c7803d0c7501de04880771605013656581c900992cbe2378ad28b973a1c222c89f111e110616785ca826304c422084450fad2cae40c895b10c52ca63558ad0964f2e242984b25921e257243ece1f12ba21f471645919a6e2b342c886f58d0a220a351ceeb0c2a1bd20cbc863032e21aa333c23d161a142e00f828a881b142c2064639860218e2331ca8b0d461842103c6630d92081c3334b03959606fc581816e96471aac56847d387461f5a226c44d0fad03265668d370fa5031e06480c6963f06c43f288e287f7051c1de83fa9627260c5894b1d958e044c4794a0b94162b5a58cc53f000607f221cc24508720da258bc1c110552c56349831893431bdc53b83d88ddf26843774a07959a038c1a08a5b140e1f0a589ca4f014d2c4634986b6961f0e0414543c1852a0a4c1e08630961b08f45794b0b89d613844504b099422287436143c182b20f0244bc295112d09fe234827f13252c1e04280e28f732b342ca87b8867721d419d4b0592b621b21e0c1ad078200d2580c573029617e42c246df90ea1b7a57fcacb02f20874027853a95872b6427083b91111183672e8e790c160e543098ac30c192bf607080cf01c9228e53988a3170614ca43ec95d0b3a21f471546818632195c34089c293b7223c4e7c9cf1d11127656c89db09392bee1dc8af3836a11f457940c182be057439940bb8176030418e4ae993321cf41104a8386022a0a0e1c21d00aa070a552c46504790a2e56382eb051606d2537c58d036128365698ae90ae901060208ad2939305240e281a68b4b2b640e0849a8b1316242d2826e932705ec3ab4291852215ec565820100aa05f4118426784ce344405687cd19d62ca4689425b95a6010412d425d958e00fc12e461d887618723d8c7b1158d26063598ad08f970e7c26987cb06bd09ee13d8992924f039456848f1941a2b422afc0fb0abd0b1608382c491c303a44e44731914e1cc2459c95b11e11d3606788e08e7b033c072419f833e1d32346ca6f1595150e5528aca82e3260455b416d82da05c21c9c3930d19132e3598ad0887f1acc56843d995b20f6426540a795b2150c5cc843e80f70c2403d407d814e01f2206c21308191cee39e873a83ab08040ea4053851e014a3c7ca4b0f1d1e9e3d3892686170f3418544279166109a1d2c38b074907f60fe8e7e957b2af4545464f95a60df432748a391462b62219c511050224ca14cc0e101d62b64539843283a7006c00b81d284cb066c132425f84be0a62335ca0f0cd524de7698936879709ac1e549cd939a2b4a540ce550b41255e5408ad88e4b2b5c53f8724921707b429f43e99216255c1f4475d849a137230ecac708720bac30e82130eb91886318862095f30efc34442df847e0b7a4cfcaf915a105960b2899e95f322bc45680e495ef0dfc1bb88b095eb0dfc1bb869e91e3134c05588f095e7091426e415b90660c64417815a89f713ec2df41fd9d0222340fe41338dd2293c2a1404d809a0d0a097c0e515a104b60978133025a11f230ec7050c3a11f202dc39f00aa016a3d8cad50702020457684ad064201943d84af182261872577c09f012e10b2576cad50702020418e4aeb846e0952574cb5b0aa1238650c88e087f308fc1fc4a559212076a51dca3b15a107fe1cf8a5480cf019c02e81fe804b06fc012823095cf1a2c0dccb2503712b8605985dd06e12b7e1c088e495b72b6c56c411b8236190a56ecad9153e229c56dc8a1173a1eb203dc08100f52b3e12b88ba95931b0c36e865c958b39e430583950c2616a40fb85150a0a) (q (ReplayFast.packedGroup 6 0x19d405987730ede1acc35580e50d76198c4418ceb15ae22b46bc8511094212ec1cf8e6915aa39540858ad30dca05c43b28807049a137415585bd015a351c6a18525001617144b482c1073e042c700874b0b9e0f7c7698acb039a33fc7818c7b1d262b3469b888704da382c0dd892d1cee182c1ca81b91a9a164c364852f087639742718b19056239cc56082d4818b02fc565843b036a000c1c3834f021a0314531410b84f226d2028c00d158e175456b8051115a0392028c7730cea003456385d50bb20c6c3bb8a4309d635e43b785dd0ba20e7c63182ab0b7a02b40058c7b1d2639a456b80b30d661aac0728663159633fc4418ceb1a8e07346a185c50a4a25a41608acd1a6e221c527826d15aa3954769879107c629842b785cf026a3c0c5698e0107be1d944038e0b049a06ec4968e770c160e54028808d1a9a164c364883d0a5e397427182b1158216844e7889f111e212476b86151dda11ec2df8b19029210ec236895880a311b445d4035943221b2006c6bb006a144456b810b006a1444028800d09a6272c56a410b8f92229c0e08ad5026e286421988110f962b4a006c6bb15ae1fb433a854d029e120456b87ed0cea153401a83bf14321aec288800d1536042c2f0819f034a0a3434441a5829e218c09b8897036200041248aa10359067e3598aca80a300d435d83bf15ae003433a8a9f0bd217ac4ad88431026069418d8001049a01443748acc80a3101c3f589b70672119450c824d15ae1fb427589b711920ffc028819e86732a8456588970359067e33f813a82ab0214469413b968a0552085c97f15ae19d409d86bb03821ff45664035806a1acc56540358d562a6c56b8035026a20140488ad4806b1aec4628afd03821dcc19f86b9006a2a6c23689c90cea2b5c2f08a190fda00341a483b90cea2a6c01a8a1915ae1aec57e81c108da27242f087ed067202cc0cf821d02162a6c23689c9022a044c46d8ad4821706ac02b804906be134c08588db15a9067e54d8035131a19bc46286750ee62b5c35d8afd0382290c0ce876f00121fb419c80b315aa0e6c26986ad0daa067a1cdcad7164a0bac44d834f075e25545648acc86932b4c01e8ad5048e0e3c48a89d115aa0e3c12384bb098a0f1c1e2806116c2129c58243459536263456b86750d762bf40e087fd15990cfe4d887f0835704242698ab4806b0ce454d898d001a2b5c33a80b3068a015435d86ab0ee604ec3b786b90382290c27585e5067e23ec1cf81f913162b4c56a86430aee06ac0ab8147098214342358805006a057c1a4873303620d3c470844d11350cfe2f28ad70d7604ec0e086b90d661dbc3b983450672003433a80b30bba210c56a8ad70fd2109c126898d1536290c2758acd067e01544c5433f89ba188c02a8625067e0e9c1cd861c8c4b122405f8a4d036e0bac10e889b0e520d3c55f84248c470c042b645e5931a19d454d8ad70d7604ec0e087fd1599178654d898d1036101a0d5c0551316190c2bb8177028e2e142608035034e06ac02d4407916e2b521a2c6b315950ce62f285e10d7606c41a2833915a609e41c2803d0c762b521a2cad70fd220544b383af1432189219cc5e50bc21aec0d8840700022b5c0e085e7153615044c6800d0cea02cc37286b302e22b54355866b11c22b2c1808381049a13842b68061065a243419a8acd0dd2290c1358007067215dc02984bb089606b42358b8486732b5c53289670c460eba16ace870b42227c44785bf10923b5c77689c2801b003456a408d80aa0232006cad7001a2e1c269895b13950036006801101020b540f08345069e07742558acd0df6263456b88a7103a1fb41c083390492039237dcad70df6003400882d5170e078405987d10aee2bb418b824d026e23843ec434583c219d41a280e48fb31aec0d846fb95362634040800d00220b545c381e115ae19d40598135068e229c407881f15a61bec1c78a430fb22b322adc55b15a52e1e25084bf15ae2b54576824715a6201409d8aed049a078447080e48c4b18943118862970b051c0bb88c9108a069a5c1c50906fe0dba5c0c15f0ff100160908127000a138a4e1c61908f522ee14786f1113a232230dc147034d11ee7698ed70e4214141d4861b03ed0e2e1c5891d06dd10f64e482ea87ff28644e1843d07fd1136226847a8eab01241f3467594e62b5a231c38308c621b20cfc319033e19d20c0c1810ea906e6565848902ba22ec10e80550371238607581c111c12df62db895f0a99273e72a85a3139d2a7656380b115392d165a2886296f7073456546458c8a25725bccacb116205ec3fc4b7786022b520fdc38503f522ee565805509121fca41fc2591175159e05a883f0acd2afe55f80030e5d2dd6527849c96e70c8418f838b049a15ca55fc45915ad28e60cf8a3907051d7e197832911611176140851108b91a5e0bd8021003a006423f84c289071a5c241464f9922323c09088090d49041e083875e814711bc56a824711920df432782e101452a5e0dc8230944304d413c8abf15a50b7651087a1152e0b72351c8490d451c4e40b871296e309342ac4a3794ee28da5b7cacb19fa14e45b14b6d951225a220ec9fd0f8a10720b8c80d02e12da65668a5b0ea5089e3288226969f1b0c5ab8672966f2d3c56548e38fd2238a485c90b03f920b659b8e7e8bbf2b5c3f6882c8b9f) (ReplayFast.packedGroup 6 0x2b1c04287810b0a058c0ed8a1f089100e65658ad509c20f242888aa5154213744bc8abf052a18c418f83250072010c03f872706fe0ddc19e848509e6298a09fc79115a619f43de824d02fe01644008ad70c521f94456813f0d662b4209fcad3027e0c643d5413f95aa2b5c09f83811166279c436413f95aa13845668ad115a62b1c3c0813f158e2b2c28880b30ba2100a09fcac715a21e042708ad70f56076c2a282f3027e279c3764403958e2b5c5698a770f56100c21281db09a60e941a780030a8a226c298865f08e215fc27c808500ca14a233ecad70fca22b43c88ad31002266428b417f86022b5202cc79115a6200456b86290fca22b4000817f14621b6c5178a3509d62b4456b87a308fe2b3456a830103da2b441e4851100b20f24288813712f1016633e820d0e8625e40bd8aa10c621c6429e8afb00c201643da417f95a22b5c45687c102fe2b3454d88248f831e44569880115ae1f9445689990a2d1ed603f833d063e019444d47a38d662b2a393cad712ce1c9a3c8c2810a222b444bc86b315951e26293894d11ee385c2cf864f056112462488ac68efb24c41cd4777827a154209dc13b15ad10a62148b5108591cde2758b7485b7122402a839f05b509560d682e104a918a63e28628821b1ce43da810d0e6d1dd61408a1488d335e44b4445d88d211723b9c8d111091d7e569828101211d3656c88ad0f591d2e51487290bc91c6656584ef0392080438c87f8871317443be83888e7b0aac5b78cea8a3314643f086111cba1cce7718ac48e5b27543088729921e387a025c39f00951bee065859e8deb0bfc50f8acb043a057402486d48d171ce434587348a97215c42885748083152c02042ab85562584495884d0a4d1bce3598ad0848711d412146d5952e2b2a362cacd119e14ba35fc4870d890be63d7828305f21a22350c46f117d1a7e04f809708511a5e3af863c8277256c09d468f8f5e0a0c17c868995aa091c2708aec8d0b07344b0467f92a6248c4904675839a2532332cd370195198e293894c8c971e24332445b95a2179c22d462591ea023c3ea44939aae0a8216ac1350926205c34d40d7808e035a07ac0f512c224ac42689d884db09b416a45398592253c675853916f5170e14d8541067f31ec0c78c6485ab35e419f82d50b1e34dc18dc5c306350b563e68ceb05aa33fa19fc5570abe171419f43398aae157c2e282650671188e3a2872c8c2338ec49645f19c7626722f2ce3b0be1178671c899c8b9f1e442e745bd8f2238922c9c74b0b9d099e1338d448b1f099c6a3400b84ce002a056c0ad1a89157e0568d468aaf02b400542c98592350a155c2ab0b1d150615585bc81eb03d42c74137968204da294c84716e513463e081b0878305ec1e0422780262a72051c0a315a506ce1138ad8835f06cc0d744cd90322c7a0a7c98f029d13165be8ad683f70a3451040e984f207ea067c0e9019d129e2948ad2871b0e34568413382662b62188c311158d120e5788ac6889b296c2ab444981da157a03cc07915b1050e0bb8142884f1aac568441d899a2b62208c41d15a5101e34b8aca87ff120c56343ed8b621bcc31a425395ae257c12943af952a1502068c0d10e990e9e070873c820f03ec083426d874e09b454586a10c210e9e63d80f515161a84308426d855631943cc8a3a8497257c118c85f124106966bc82ab0b7a02b463d802d0ec22af4118824b12d209b40d282c90c3e33aa1cdc8030f45069667f8acb18f61d841f6416b9af233fc1338d4d02d61a141258a8b03490e1e5688a9b069333fc1338219046235e412589690dea09b21a2c8af0d1d0c6e2e2831a867f092c69b8b6c867325a4125431b96da092a0d2c1a512d10b563508ad0853703d42de426d9a8e350c29242659a9a14bc4b742318016351c2e241bb83821eb203cca9b131a01e20d2cd471ab61122016cc7b0ec200b20cecad1031f1e6451d416b9a9a002c2e385c50a5e34e46a2414382b2050a065c4d1144d031e3ba8ad2818b385c70f8644811b3b4c30283950d7e24da028c28d11cd00d61cf808c801b129c48a400787721dcc33a800d158e17542ec831b0eee2b5c35d81c1148613ac0d8876f00a21fb42ee8b6b0ba202cc01a8a190d661aac00484810492053c5658345118a05f426e8471033a05ac2868509031e134c4aa841315aa0c0456b87ed04922b345218481118a067423884eb09ba053c0048a19018e19ac3b2882907961e34003805715ea2b2c1928061017e18f4062821d02dd031e464808f15aa0c0426e8acb15a626d41be87af064a0c7403080cb017e00cc46d863d113600ec3ff80c7122905ae56b87ed0492290c2758481118a11c41fb814b11922b541808acd033a13745658a1907fe057c0b5830109022314565814f143219ac14d882909a625543c68b8306de0f2c02b8377000e102434f8223046105ae569837d04520c742698085027605ac2c2418f95ae1fb4436829b031e099201acad50a221dcc33a800d158e17542ec831b0eee2b5c35d81c1148613ac0d8876f00a21774059830105b22b4c3c4876511c200d435989dd159625e456681370d921a4c18c8a54806b2b5c3f683a5104e00d20cfc4110c9505c61c18ae5142621b20a7c815100d04de33b84d6821b2b2c100815f15cd01460288703001a2b1c2ee85d10baa176418d8c630556))) (q (q (ReplayFast.packedGroup 6 0x5f435586bb0cfa33ac74989d9129e14944b4820107e607140e481fd038e0d247698d790a1a14245a48ad51caa2c94270863d021e2b542708e5506920ee47698b4904021e443918e17017e17bc70083df11ba180c4ea83951cee3a2c44f884902aa022c27a84c1068a249c0e083570fca092454241559e621e7c19e89431dad043e4f185cf07be180c1ca810f077214242608345124e07040a180010fca092429e890509b9043e798803b1c2e28144ea8e771d16227c424879f1dae223c7438e731cba257470f8e0b1c02023e1be86968077036402d85b30a7900be56a84e108de091c1be8325006609e4047802f0c4a00ec15c40bf95aa0df40aa408d817e1372032cad700ca1f6203fc6bb0b49019603f8139004e2b5c368805704021e643b787710d7619f456a830108fe028c0be83f3079211940c184e10412078405a80e500720f6426c804500862bdc08783ad063a0194422407f811a0ee403f408d95ae1f6203fcad5004e015c10086d11cd23c0c355877106922b5c3b781390d7619f47498d7919fe1ee414d8d070d0a163c0e68ceb13b2253c292896900fe05f41f981c5039207f404684970f0239543cd87931e620c0440288fd09c21364202836d09e6173c57b83df0d36180c0f8830100ae1b44100817d19fe009c0e687710d560d246bc87b90536341c342858f19d627644a7852512d201fc1f98e691e062b5c3b781390d7619f474981c5039207f4046840509e6136457b8781100a087c013893b128e0c0427089fd100a1e04508884f16ae204c583831c843f25ac3bc89970b1a268c14241f1889a07c44fe88050402213c4308a7b1026385c138831d140a010c3d7822a83e325ac3bc89970b1a268c142408d9e6239541808b2511fa1364202863d06da13cc30885cf15ee0f7c019808d1c021f2203fc3010d76009c402817d02721dbc3b88ad70da2080402b81c107e6071c0e587930f360d144938a770eaa08843f28b250cde22dc52186db0c7a09ac03f806103e210dc1bf8af505960e64243821e8c23108c20d86d484130a3410442c7802a0b1a115c8611c2e39a47008e0b1c3e39543088e7704550f6656c830107b20a9427684df15ee1fc200ac39f0de202d44084013802a004c3d78854902709341238a0c9023011408244418bba2a7c2204579922215e2404c931101e092a3d2cad909c21e92403c7bd07e5009e56b80270fb32b6454d87d890030c1418182e1161619a446447f187320dba3f5c06116191f7603283ac8fb31dbc09c86bb068a10c611081ba885710ac21847bd8c7a14f402d46a38d463972398c7471155042e1cf810a8827104c463402795aa015c10086d1004e14342848b4915a60df40be83f30d2d172e569837d048e00cc192831f8052219415a4027804e2b5208ec5970055009e5bf87310da233fc00587b90536341c342858f0b8a380c18f82650b9a3534569811d126609e470b852f1d261ef47818e690402015c0e685cb004e2b5c52789eb115e22b407245cb9e6234dc6a08d570bb60a8446e86ab19d627644a6802b1c161d2c0be8d7907e6395443e81c503921cb472e81fd0b9508ae7348ad71422213c4168e2d1d1608aa2e5ce77158239cc30185ca8e632b4c08e8933026a0c041be80270f7a1e044be8a19120e09ce1128997136209ca18fcad3023a24cc1808027138a2b5c3b787551585047601387bd15a62b5c36885dd15461e643c9879b0bae2b5440b895b16ee04e435586bb01ca125442f84cd023a1f9433c837d1242294c1268935124a2ae45a7831e86cb293c39840a389e60e8c10f4033848e1384030402795a6080456a824709c21e64051893306fa0c0413e832500c208941dc846f09ba23240478625017e1ebc29e803b008600cc01382ac81470ee4569846f0f322b5427082470402015c4648b7701460df41b283530f5e1f56112803302091f4656a838f01020892172ca0505c91f26705872c8f83101420788f48f7b1444569828112f1074673f8e8112160cd419681d08d2f2b5412384e1064a018434b47b998f618ca3daca4f0fb91c46388844c8f5713841f98023038a2bea3d1c47d024a298a3c8c15d09121b520c1c979030618c23aaca4f068a27ac4568926827b20a4483411d823a04f2396c5bd0e591c9e69b894c8c1b395430646a393c6265233ec85f0ef90c466bc896884b72024188413d827a096a1e3c3c7119104ce56c897f02650fc63bf8584864b2b5412384e10649096e1f8825a8c531e6c11c458b8b1a038a112cad5048e138418e415595aa11bc12384e1044a055418e431f8f020c7c10784eb0b1515fe0ea859a8a633cc40038f2e8a53022c089810e890b006c00c82eb01561d52224c8010c511106453877c876b0ed4225442591ae319430f8ceb05550f5e28883d685cb27541728610880739dc3028e8b072a227c35142cb89e613b457142c39d1a3a1c16182cb08810fde76989cf0b46223c7468ed712e90cf66bc8acb039a08644a785910d890c7e192856d063e2b1c04283910f021602179c465139107ce50c8a8683df099469c8a8882ff138448c416383de07cc082413f8f722b3203fca311466293c36d84dc80b318c44bc40398f222b4c4008ad7115a1f943148ad100b22b34374817f0cfa09343de813f00722b542708acd0792119455284dd07ee2afc0a5856d063e) (ReplayFast.packedGroup 6 0x3cc0f48b2d03b2075c0f3867b138a09cc26a8b6102de121c11a823b11860c8c31e40f386da38345638ad506021a2c7818e551d261bac0798e5d018a23ea079ce770c162b047398445077211bc2708e8713921d6c59f8b1881e32b1c6bc8c6519fe149c47b894d1a9a075c4e2810081df0dac355836d18ca150436382190abe07346758cff0a4e253c29285570b8a2d6c16085cf16fe1aec09c806b158e015c63d80ab15ae39a4077852315aa39542bb83df1c2e28144ea8e770c1603c456380ab15aa15dc70b83471caa1d8467f8e93039a319434589c51e0635e469b8d4d019614bc70680c504d239744e78ac1088a025c79840f19c02382c70f895d1cba39dc56a8ac10c160c0429780971e6203c46a68b2d080903c6749889f059e380456380ab15aa15dc70b876119fe3b8c0e68c650b2e03c44e780c71af223da078c88f07b63bac30c8a5f1af234dc10b40ef95ae1aac0be8b7f0d762b4c1618097949e07044f5406b812e15840358ad306d62a8c2f386eb0f32203c4fe8ad50d7603bc17f848908fe122c4b6896b130a16c456b845d12521d0c17889bc81df025c2b185e702fa015c1b5867b0d7615840358ad315aa1bac4898ad706ca217c34e80e5074a1bdc4de40e9913e3cc422940e7958e0e0407c80f1095a2b5c042885f0bc61a7407240df958e06dc16c828a812f01ac569880f13fa04e436386ab0d76025c2f488bd092a1f140a082610ad6081412e85590aa2246c425864a812f05f435d86c7027201ac5698ad515460dac3758ac700ae2b5c1b2885f07020c04055839b0d3a06c40f083070b6a0214256811901be2b1c2568119022e2b5437582130c8208041f981cb154e0b2c04e809f012e128c23340df845a00c431f80df07e608040f3822301de039c221870105e21cec26a86cd09be136c23c811081bf2b1c2568119022e2b540e581c503322a9c55d83930ea901ae5638ad5071e00f4551836b0dd603a42f386ab02fa01ac1e487990c82035c13f882280d70dac56a881701d2158435d817d0602179c563838f007a2a8c375862d0c662b5c055864110be037c16b80d70c6a03cc078849506ea1ebc0358069054a068448340e9958e02ac56a830101d22a8c363859f130e2614421898307a2205c1c7803d06d61bac02b81390d5605f44ef80e515ae256c42f830705862484042822d106212b410982110c8221b408c82010fde0fcc0e58aa70eab0b2c04f84668b3f167c48f85e90d161aac363836b00ae1aec0be88bd0eaa28f442d864a8eab2a8c3758ad706ca0b0a2cfcaa3102e1a2c33c86ab0d8e0dac375805702721aec0be8ad712b60d9442f892114ba0b0c4fe8a3d0d3a24bc491848b143a03945a78ae50fe616d4536810c85872b1c56a80e91af23cc4734836d18ca2b1c2a0802d18f61a142af8ad51a6e2a245ad8e551c061f2413685cf07be39dc3058e0b0ec233ac67f80ab163a385c3458f03060214bc0e680cb018a3974739859f0b420b0c237809113921a240fe863700d21eba2cfccff01960ac42cf8d4d0ee6079c29d427f80d209fa254c3850d1e12a230fc61f19fd1d164a782c90ae233ac30f8cfe8da72b4c01e838f048e024459d891481d30c040744273879a0f3c139468b88fe0be61e482f88ca7216443089f48b5f0d3c08645738dba16bc3a2868a88bb217c3aa441b8e160c1a1fecd3704d10e962da83070e0204320a0c1410eed0dde1dc863886d70ee456b8ad511fa268454d89830ffa22bc45680e485f305ec22e4295852a194a16cca9111b10aa6018822c854b015c17f86d30da909ce17c836a849f09e4481421b95ae1dc40598ad50602093c40280070bba1db401386dd14fe1a4c2d2878107721384202840f04e61fb450c83190552286405985dd0ba20ee41808007080a103c20d84f309c20a9426c88050bb21754210805714c2240c34c8497120e0af41bb837f08e222c41fe81f5028e086c16542a990da25544b283a5055227f448442a989ba0934409857308e227e450085f911aa0ff210dc21b002909ce18082a905b2125c47a424f8ee217642ea84210bba001c0598ad506021e04569837d05b2093c09a8a19120e11c413983b90f811dc601386dd0f02110a3b6cad5060213d43b686e908091db618084f50eda001c202476d804e1e0422146cd80ae057c36681bc8eab169c0d846db882e1b12138cad9093622bc13846d191ee2d1a2d2ca7f0d9114a654d80e501c21ed2248ca9b162510de37586e911f9055641d815487b303fc24842b98d861cea138cad91536263414c80e48493202c4528ab6823f047c44d422b839a253a10fc6eb0885082639388f683e3172c56a4183851a144457c40278eda009a0aacad510720df41238ab10b0102fe055852880cb14f401a81ac804f2b5c3ec80650a221b44013806500ae08044028ad70e0602fc4fe817d07e607140e481fd0ede1aec09c867d1d261d547988d7919fe1ee414d8d070d0a163c0e686ab19d627644a7852512d20d2472a84970a1a14245a48f030a4639a40aa802704021e040ae872314f6038c2c6896a82ab278c2e783df0c06023c7008e0b0e5a39dc74584451d0e39cc72e895d1c3e385c4308853021f28f44d38a0c811f023c56a40bf8f321b440138065039a2b5c3818d791e06148c7348cff0f720a6c68386850b1e1e0402b876f0272)) (q (ReplayFast.packedGroup 6 0x2e1408ad30a46380409a86dd13e2061c56a81651cd23a4c23f8e17070239542978d4d15ae08043cb879b0f3233fc63d800b0536171c68386850abe09942e685ef07be13bc20381fd0c0606841808311116610946bc8e771d16227c16782f90f0215cc4f3858d140e1bb217ccad502ca2b5c63d829b1a0e1a147008ad31cd23a4c7718e5513e214bc6a68c65002e1e7411584471a6e278c30984031c1623dc2ce80c71cba273c2d0888f0b7e29447988a4f133e27aa0b2c9f10dba2b5c17c8ad3100618cc0db85dd0bae24c43be802713fa188c45281650e7518ce31989788c5f0bc4317463385f22b4c56b8add07922b54180895b13e2191431985e90ae518ce1c680ab15aa0e0436e86410996236420386328c8b1dbc56a82f915ae2b743cb8ad302f6080423f84ef09e20f2418080ab070218ce56b895b08fe2b5436e86bd0ae617d40f08307051618c4042815915dd0be623f8ad705f22b72316ca7f0b4a2c52006c21b00190ae636e82b88c1b1af430c45978b3a397213fcc650a82341c4b0855f04ca149c4a784931caa35346ab852f18f6165c01581d51c2e002c2e382c10bde0f7c13f860d07fb319470b83fc8c5324c4484461990be1a740d84343837a0d0c0af82010f15183672e89cf1cf22b0430584448bef39a419945f595461df435d885e8ae7279c4f985728b972b5c54d89ed0e9a1eb445780e48b63060c01c8ad7068a249a2cfc04902dd15ce43187e501c9062e4b385d107621ba41068a770b6e1e64072869305f622b44cc87e5102a076c47f818b0a2d15ae3df83450441158e402866f166900263cd80088abb09e43ca42fb8aba191c17d44db95b2136c108c27d15aa11bc123837d15b20c0427083b911fa089401980430f5e26fc0a382110801124e6a6852f092509ae35e86bb100a1e3c54d879b0f260d1411080e50cde2c5c3f28a4704d60e0c4aa886a8ac31af435d8ad7012e2a6c3748345044212a459381ba8a0f12240be868c89b70c0423784e1048e0ee43f185ca89ab0df4180878115ae09e413b839f09120b6c57084d5052205640ff85d7095113563818aa30add12a621f848900aa1e042cd8291040205f4072815907e600043de44a38dda21ac3f7818083872b4c3c089a3134e26a450686290e3506be244839f159e20fc0ae8035037206bc4df81c285db11ac176403b80aa1224592803b155512462918e1711ba28a477183ab1da63cc4705859d003e18320bfcad9060205fa239c5f70bea1042226c9470899115e090812715f50a5656385450529081e3cc8206887310e40da4071836a18f4038445394461f82212ce0115a6385c29189d688071e7433a43d99c1616721d2c6dd0f3219021c9c42504310e3e6a68506840b3974102859c81fb2b1c2e880fd07b1007e2f087290be1005e00f801d002e2b1c0558b0e86eb324432f8c8e85c70b8c036436b85b6130a088c11107190cce2e781d507be100a191c8b512250b663278a2285ab11bc58e8b0c858701241f941d59c2e28140ea42b78e3e2b4a157c135100a024214ac65f07fd09fe63282ab0a4e253c4f18ac70a5e353463d87610332288c062424987563b4c70b8f03049108b61168b0c8493173c50281d507be1daa11ace0d1c3e1912104ca2504d105460a881c5139208240de41a795aa11bc48b824704fa069c5768970845b130c17f8878821b15a408642118c6e11f2083cd65020e358a104c2ff0d5d08163328e0c817b02f40d440ef9a9a14bc07741e9801a068456b41d593aa28943e441b7801a2b5c0d0cad90dd21242099cad914ea04ca0ccc2091c1905064a78d7913c501ae2d281d501710036006818300d504e656a88b1118618f40418333064101ae0358497001a2b1c3698ad481df165c6bc88f6801b03bc1b5800d03ae07640358ac7095202ac56984970c422b52077c36b001a01ac0778ad315aa2a8c50c82b703b21bac563805706020a5456b8a8d0f4903be5638ad5071e01ac40b846f007a0dac00681d70d1e245c56b8651134a08ec38b8877055d00360358ac700ae2b540068139001a01ac1b58ac715aa0c040778a1912fa1bac48b843313960b540098907074627fc01e8ad507020c0411286890d2e26c404289bf0d4104e6569849702f6201424b8381060228644be89cb0d362b5c26984570fda29fc3568b450ae61a02006c06b027201ac56a8ac701562c74355881708de0e04345849702fa2b5c00689a482732b4c09c8ad7102e1aec50c897d12b61fb453f89a504922d14340884308b9044610083f2801b00f44e48247001904067398e771582182c2228e87145607f2078c55f0eb22d6a077c473072501ae1b586bb15ae2b541808139012e01ac596840480d70dac35586c7043231942a0855f039a33ac67f8527129e14945ad836d0d7603bc56b8e5501e238043e485570b8a0b042e783df00d62b4c7058e690272025c7988799100a2b541808b5d0aba2dfc37581011e06279c0c180f30dee1012080cad30a460c042ae8e93158e040472e895d1c3e385c2bb80aa820339dc3058ac11ce611141dc84e11d0e1d6c59f853e81e72cfc58840f180d61aec0778ad71a6e0dac355836d18ca150436382190abe07346758cff0a4e253c29285570b8a2d6c16085cf1caa0f7c5638ad507020c040be8b7f0272015c29780971e6203c4706872d1cd2) (ReplayFast.packedGroup 6 0x281a04cc00b00e2260c5bf86b319fe34dc13381cd0b86341c4b08d41012e38043b08c7b1caa35e45448969084a148c70b831b0bde0f7c7988e931e0631943ce86db1c16167472e8e791582182c22289cf018e032c3558cea812f01c41e88ad5012e2b5c0d08b7f0d661b744c389850702026c45a87990b6e259c2278323074a05f4247811b00ae07a4284850d0131026e038809715ae06845bf86b30dba261c4c2809b0f8e13d40ae821d100a2b5c48b8ad506fa0c044fe878108861c8c0be86bb0d7a038c33e80850b1a1254072848b00021fe434f8651038e072c31e808b00ce0d5c107832100c6082c14e82a309be1a6c1cc83b481372b5c0d08ad500e2260c04b89170136143428483d10d56245c56a807b06020e040ab84e108de091c56182510fc607ac12a80a0813300f40ae84f515aa0c041c0821d0a6e2364098853b02de0a2c23388c301320902050c4850515026e18086b1002606ca04bc00b16fe20143598cff0a461b7470b807113063cc44c389851d2639540e68ad71e06025c7008d790b8605ac68385ef12c20f7c2af826512d2109405088b50f32259c59186bd0c920c8c1d2817d19d612544ef8783012a1e9c36f80f3129e29b44f183831c161b642ce88eb1cba1624734809b020102865bf8805012e1b740388987130a2e6c05087c70b360394569844d0b1a070a050c761001635e40e68b7f0d6633fc291807113063cc47498f0304fe1ecc675409b83da2d9204bc8050dba2dfc0388987130a2b5456b803d012e22d43cc85b712ce1af4227864906460e9424a89df0f060b5c31a87a70dbe03cc53688eb1459025e0058f0315ae06840e68e9300e2260c7988b7f0a461acc67f8d790ec21b7456a8301070226a44d18225010a17041428ceb0f0209fa028c98307a22b5c0d089a9134601441084075879a20fa038c07100ea12247498ad703422b541808e55039a02ac02a8adf02161aac0fd8e0119d603d467f8349037235e42e1855f012a353435d8265129e05f435e896913c61f3c04b85930f92382c79883df001602546bc852f039a3c0c15e806d03fa181472a8e691cee3a2c2228e871ce639744e688f71a6e253203acad703422b5418083810f0e1a64055407195ae068403a86ab0a1214340478ad70016068403a8513100a27f425286bd02fa1aec24580710a1a142456a83010702025c0ae84f515aa2b0c1dc81e703be07ac290809b12ee06fc096813906560292038cad7034201d4284850d0d5601c4047cad315aa0c04048846f0fa2023c13e87af137e186a038cad70016068403a8d790a261aac67587cd01ea157c1328969067214bc6a68e171d2639540e68f0313fa148c40284a50bde122c35d817d0d7a33fc1ef8097012a3cc44a789e303aa03bc56b800b034235e4291850d0a12144c78180ab0ec200f467f8ceb1d262b541808381039a089423783250066091c128808f132226d40d480a101a601c413f810309dd03be7008e0b0b3a397473c8ac10c1611144e780c711ee34dc4a6407580ea1aac56b80ef04be27ac45788ad01c9097e56984db15a9094613e8ad5060213843e8808f137e069a07acceb043203d41558797080631ea077cad315aa293c26d407581de01d456b81a109ea2b5418889bc80eb03bc355800b147a287c50e8a1105fe02ac03a41b386020e041418273036507d6393802a812b276419f852680eb2b5c00581a115aa13841808311093a0db472a8ceb0f9a08642af826516b607542ab85c50582173c1ef8e691cee182c79886dd1d263c0c35882111c02382c2ce8e5d158239cc44f82cf05a2223c74383d91cd22b542708ceb0f9a155c10c855f0b8a0c0472a8f031e621274108836d16b6380416085cf03aa382c1ef8e770b3a182c72e8ac11ce6227c16782d1111e3a1c73f8e81111a0cc40fa80fb00062c6423e84c302ea01d42148179012a094412f8296880728ec63243d98ef61e0c416431193d61aec178c6bd038107d67408e7f0ea61162077cad703422b5452780ef09ea26f2077c6ab001628f417f8a11143a287c67f8ad703422b54180873706da395410c8ceb0f9a157c1328b5b03aa155c2e282c10b9e0f7c56b81a115aa0c0439b836d149e3cc452d8ceb1d260e041dc89bd136e13647348e770c1603bc108869a81df2b5c00581a109e607e4375880513fa395456a81cd1e063804705859d1cba2b04739889f059e0b4444789cf1d0e031c73f8e81111a20b42cc83310c7a1d043c9846b086a0bc40fa85b710ee31ec506876118ca03ba17cc17702b21fe2146c4d312b6272a0dbcad31c020f620c3cad5060209f43e88b6080172b5c00585110341059636f86b68017002c56b83bf0341002e56b800b034104ce54987a10af5002e56a800b09ea25e433b863880a32b541808385086e1704112400b95ae002c28881a080172b5c56a800b051a0e040288a8315b9002e56b8ad5070227c40058133060200340b2800b15ae2b544f88133060200340f9877482cb2b4c3f688b314320d7a005cad5070227c456b80ab02ca061c09a828115a6002c0db802713fa0be44b1400b95ae27c456a838101560594005818685f31b743c085fd0c02188c07141878d360d1c1828ada801705940558ad507021b7456b813505022b4c00581a1060222cc2b989e703c216d41af86ed0c421fbc26481590c5d))))) (q (q (q (ReplayFast.packedGroup 6 0x35e42888f03039a002c1d58ee30a46385c5bf8e551d263b4c63d802d034a1d844b085ef0abe1d141ef82650926278c0ea86ab19d608bc04c859d1cba39e4560860b113e0acc42486131dd63bec28283a903ee2524272871d1dae223c4e783fd0d6633fa027c0a1031e2b5418080a10016138402783b912f204dc2978d4d0d1638040e683ab1dc6148c70b8b7f1caa3a4c7698c7b053639a46bc843f02d633fc2f78d0707be25842c7826512d2109473b860b072a2ca46758095013634dc705894d0b3a23dc72e80c71582273c44f888f0b923cc401c85b10d761f1a027c0a115aa002c59283b916fe138418083810156027426b844f03be07ac0ba848505d62bcc1f38061009e029204ec0a1031e353456a838106020284055836f068e14bc0058b7f074e3c0c59281f9039a0eac77188051c2e138472a8e931da62b5c63d837b07460a6c73481390aae171c0be86ab0d66069c6758cff043238044ec855f129e026c4b784931aae382c0ea85cd0b26281404e874b0b3a39dc3c7856b00123974305866f158239cc1ca889f0c2621247758efb0a0a0ea40fb894909ca1c7476b888f1d0e39fc740882d121a0cd43c98599057211e45c040a5847e1942050c00b07722b5459284e10d5602844bc8aa501bd0286355800b07722b542708ad706021d6c5928b7f070202940ab891909ae077c0f5817502fa028407380b301620e9411f80610e19039e56b85b712ce1af435d81c116fe039c07288b507da0e94154807481bf11941c0801705d62e141138630814302ac1c080a0814b3c0c355800b07722b542708ad706021d6c21b8b25100a2dfc06f87990b6e030439c874902ea029206fc0ab01bd039e3f2854c813b2b5427083011d2626f424e81f5013a380424840df95aa0e04180836f068e31942a08ceb0556157c1328d4d0aae17140fc83ab07723b8c2918e1709c239547498ed3045e0dec1d1822b08d2026c30e8e6904a2355c1608425140a137470085db1cee28a4705860b0b3a0e5472e8613158239cc44f88491dd63bec28283a903ee2524272871d1dae223c7438e7f1d020c4c19a84ad022a1f4c235866681b70e9c2b540bd878e1eba05dc80515aa1384180846f0d12091c1e38397131221dc35640af8a7e2c6418a843b0eb9029656b89670f321a4c59f83810156272c081828b000603cc152834a813b0ee456a84e1060211bc123809d11ea0f1c205823316bd027656a84e1048e0a7c480818680eb07840ab847703590146057805315aa0c041c0815709c2227405886f1046e08fc05d8061063a18f405e400d92fa27dc507890680172b540058135100a0242005cad5001601d4369400b95aa002c028897d15ae068424b8a19120e27fc00685090a1a023a03ac00b092e0142006cad700a21fb450c81a1001a0a34431406580ea014c03280ab035d026e0e6894f1af2278a028cad500a2029404d80ab031e1acc56b85d70dba177424481a1073e01540dc857f09aa0e9c24a8ad31262203c2eb86dd0bba1aec42f81b109a2291420887f70a8a23b4086409b8136261404e86e701c9027604d8987130a0f44028809d014a2b540808ad309122a8c35985e702fa2b5c02a83a500a6068418080ab002e236426186bd01ca039c0f085b3035a1bc411b409b80a2029456b8ad501b61b9c04d86d281b701440058aa30d6602742f38ad712be029456a838102360e9456989fd0136194c2f1808501b5027e3e781b2813b01440988987130a210c05280ab15ae06841e886dd00aa0e7c2448aa315aa0c041c086b302362b4c35c87cf01be095c35e80e510be07842da826f07360214577809f013a0564233849916b1046e00b86b9023506be1e781ae8367005c1c0863d05d60be411381ac82632b5c00581a1014a014c36e8ad5002e01541cf80ab0912014455183010702256c35986b90f9e046c5698a3d013621740f085e9115216d4137863f01be021412b809f169a119a08dc48904f20b8c1b540db8b6e1e642f380ab01b5040656b80ab007a179c55186dd0d7a0e9424a82d7060d03be2ee8ad70d7a17d2052c051014a2b5c2eb85dd0f021b74005881712b62a8c35d897b0d7a0394013885f092a1f94490867910d60654304893516ae038a052c05115ae1b741b28ad503421ecc07785e901362b4c0fc80a481df014436e87b315ae0d940d080ab102e256c5518ad506020e0427080ef03f22b541808381044a0214183809b014903be569809b11520c1c0be8921010a027425683eb08790296047850d09b5026e35d860c80a301440554099839a383439388f680e30b4c166837080a31b7456b81a115aa01442448b7f00e2261c4c2830101321e043e3829101ca05640f08b5481332b5c0d08051012f2b54270801706022b7c24482cd057a01b423e842902a605643d88b5480a3025c36e807115ae0684028850d0a122b4c56a8301070226a44d182250b82023a028cad703422b4c0388ad50602014435840979c2e2dfc00580711306261c4c28e9315ae39540e68f03100a148c3598cff1af2170c69b8d0704ce25845448d41063625a42f783df012e38042128099116a259c22786ab074a277c2c886df0d8a382c2ce8e5d1e6239e43058ad51582111446c890b1d0e39a4739409980e22dfc4028ad70dba261c4c280990f021f1c2cd89df01ca1e6c01386ed0b1a) (q (ReplayFast.packedGroup 6 0x31942a08d79084e03d419c85ef07be157c1328969039a33ac4b383e50a5e353454d8f2f013a1b3c67f8095129e278c0ea81990b3a39743998f03133e27843d6411b9c061d7c46e8f031a6e27545628d410d45027e56b802d15b22a6c374809f131a126c14c88af01c9027e56a809f0da639a456b802d15aa002c04f8ad304da380c63d829b15b22a6c7978e931af207343af81050abe34dc1328d4112d2278c089cf031caa164c1ef8e1707563b8c76981d50492382c5628e7f1d02223470f87da813f044c0168ad90d5633ac2e5800b1da63a4c6bc8c7b053600b456c8a9b039a04142af826512d2025c4f18ad71caa2b54055839f00a6046c70083390b9e0f7c70585bd075614bc6a68f2f1e06146447b8d37013d046e123846f10021572089c761005a1aac6758113099633fa089ce9315b22b5c53b86e90226267c3a841139af2073456c8a9b15ae148c7978f0304fe02f41d386bb0375043617f84b0820b258407a861f1a0d040e3a1871882031acc10c40db8f32174417d40879df6034a01ec50d16920ee4569846f007a07e41c280ab09c2091c31d803b11ea0ab41a8808113a60c9c04380c314c5034e2828ed707521c7438340a180f6002c2708157164a028204bc097129d02f606d8ad681771224215409f929a025e4ec843f19fd01ae53f806a80fb11943188992805b00b4569800b15aa0c04344803b95a6091c270809108de02f2016c02d00162b545bf803b164a0364227817d0d660176244805300aa027a01dc02d15aa02ac2bb807d087e0c0402e800b073e00c42868b8311f613841dc8489012e2a6c4c68ad70dd202ec3598ad715aa1ba43c0800708860d14100817d0d7614a401d40bb89360a644578926812f2c9404b863d04020be42cd864302fa17fc3008aed0986093403682ef0ab5025e06c8ad9164a1384180848900aa0e7c02d810502121b5401d863d0f46054c4df8afb008a0494091834d05da0b2a03ec02d15aa002c03e408d811a210203ec30115be0a3c144805509122c940be86b3013d017636e800b15aa0c04016839f006223ec4028b7f09c20ee42448b2500fa10fc31e82f90c86078457684a9049a17fc300855b0ab211c423a805d161901f6055809680bb0ba4036403181562b540898083113601743d4402d806228644028ad506022b5c016878100fa1744532804f004e110c10f80d280fb002c1dc803114322b5427080ab164a01f40ab821d00f605f4359809b05d60264045863d05862bca03ecad5006200b403e8d7916fe14447818ad7001602ec70081cd18f60a6c2918e171caa3b4c6a6852f0d5610fc6758219067233fc4ec855f0bde253c13283df0926278c2128e0b0b3a397473c8ac10c160acc080800712c6009c1354101839a39547498f3107ee031c47b8d371299034e3748ac281330f9c44d80570f9501f6180838115ae0a3410d83170d3500b61dc8ad700621fb450c880516fe2b5401683af01a21b644388873009e13d435d807d0a2202643748007131a0704462864914020f2a04ccad700162b5401883b9005a2864402804f09ea2c940ab84e10702133c0ec80ab014101f61d784e1060210dc48c83b3000e29cc0e08649151d013e4b3833b0dba29fc103402d80160ee456a84e1070202ac592802d02ae01ec050402d95ae002c01880bb1c02073463285410aae00b4524855f0b8a1d8463d83ab0a46201470b8b7f1caa3a4c7698d4d04ca14bc36e85cd0bde0f7c03e85111e0635e43a289e312d20754705859d1cba39e4560860b113e0acc42486150d561acc6758cff07fa273c1fb888f1e6214c476b88c5001229747768a0113f220b4027847a80fb2b5c0188a7f0dba02ac00583b9143220145bf8ad509c20e044e5828d0f961ab402b84c910ee18b427b806d0402199c308846d1379013e69b84fa806302640c78ad500fa01ec10e800b02ae31ec14d8099009e35e42888f03164a07341dc8ee316fe13841808e5515ae10fc1d38cff0136341c4b0855f02fa1aac35d8ceb012a253c292896901a6130453b856b038200c431e82c30459034e1a4800b07563a4c7698f3111120cf40f584851cd207f4199407d98f60a6c04c804f1af214447818ad500162c940e683b91dc6148c4028e1716fe138418083811caa3b4c56b8d4d0a5e10fc1d38cff02d6341c2f7896107be157c132896902fa1aac35d8ceb012a04042608a770ad607040a180310c7a08b40248a2b07e6034c100831d11e20934313403181562b541c0811300c201f4079823f069e06b444d803106a21592080cd79075639547498f31067a07545628e5d0b3a383439388f681332b5404c800b0149039e0058ad506022b5c2db8a7701e6259c1dc84e101ce0ee452c818081e72b540418a0b066e1ea2073c967100a1b7c5798b0d03da21e45b28821147d037e0058157164a0ee42708381015601ec05040a582ae2c941dc84e1070202ac03d80a1954e08740be86b307e6026c024828a8137052457f843b07f206b204cce550a46385c6328541009e35e436e8b7f01361aac1c983390bde0f7c2af826512d22b5c2db89670f3214bc6a685111e062b540058b251dc620141c080ab154e05f4359809914ee03043fc82ff013b1b7c079409998ca33ac67f85271af20eac72a8e931da63cc419e81d50132165c562409b8a5e35346328541009e) (ReplayFast.packedGroup 6 0x85456a802d00162b5c07780d7014a2b6206bc0d71152229407240d795aa005c0558381005a205c56b895b15b2002c01f891d02321fd406b82ff02890466016891d0d562b5400b800b15b22c940558381154e0c0440b84e115ae06a417f8487028a000c3c2806d006e17b408c887701861ad4042824d048e08fc2b485850aea26fc238877e835300b448e85eb0d56002c56a8ad9164a02ac1c08aa70602205c5518ad712b6138405180d700061e1403680370bda046443b80850352030c126823f0aea156c4df8a0104ba1554280847113ca1cc41f8421595a600f426d41458bd6205c59284e115ae06d433382d508fa07b40ba847109ba1d2435d88bd0d661dbc12683790e76051427f826081872b5426e856d018618720d4c06d01562b541c082f70c3a02f206bcad5002e02ac1c08b2509c206d433382d508fa07b40a9847109ba10a4217824d0fde1bdc5548574807f1aac56a801700162c940558381154e00b440b8ad712b613842658207042a23640da866705aa11f40f68175029211c426e874907f2093406b82ff0d761af435c876703521cec01f82630aa21a4443a83190a06169c22e826104a9035e00b80ab11b206d40a9830107022ab4214842f137e06443f786f70102035c2b342558fca2caa103caa30996205c56b895b0af61aec35e86b904020fcc02b8049036a130c0f682ff10ce0de422e8318834b39a40d241e783ce1c84282818b040e07da128c1cd16c509260c581f683a3288c3e48e0b139a397411941a783a2000c0d3424183160a9a11bce690467070c73983950396184c44f8938845f177433e422d8a36062a105ced7041508ae56a8083066e0eb2074c6030d820e54074421183323bec10882a6844f07a449c421b9df607dc108c5050315082e76981e70e4214140c582a7040f0ea4102c3ab03d1073e76b81e6837f385c2f78a250b25069e73f8e8103fa0cd419681ce834b070c7398395037e184c44f81a711f207dc77d81a483f70e5444f861311f2069c77d82a7034b14140d241f587b618520f5c3db1dd907a6424861483cf212477641cb9cf23a320e1ce770c0d06fe73b8e8c8377155c2e341af8aae17120d3cf2f0b510696797851483333cc42d4418f9e6216ea0c5cf310a29061e042826e83031fac56a416f8a0e2b2a0b1c5d3101104e647181b0826f11541a1407f96fe01fa099c6bb15a104c61e48136812b0254568412d8d7a2b42092c9bd15b100ce0198ad482471b8c1b240a38a1a028a08dc27905b504660088226822f00d415f41138d762b42080c6b315a1029e1eb8ad8813b1acc568407185ca075201ac2ab059100b656b802d15b21ba454d8035131a126c14c88af01c900d603880350de606e201ac03500e2057437981c9043a012435c816e806b2b541578ad7006a01c40168ad915361ba404e8ad3020208741d8817d15d2029c523878f076217443c089670dd20e2409980e507061f9439f410198ca15042ab809d15a6148c7008e55039a385c00583ab1dc600b456c8a9b1e5e3a4c7698d79084e0404675855f0b8a0aec2f783df0de633fc293894f0a4a25a421281131c16167472e8e790e662b043058f03113e0acc0bd82f30b9207f44478e871cd239ca089ca9b0de6109c19e409d806a063c016809d15aa002c123846f1a6e00b43558ceb0f9a02b463282ab151235e44b48d4115ae2b643748a9b04da39541d58ee31e5e3a4c7698f0302260f4411e86f303fa16443628e690665044e7818ad51a6e33ac3e680ad05562a246bc89691a8239541d58ee31d263b4c59886b3119616440fe86c50bed02760058ad915362b5c140897913da143c1db8ad5081a091c237838115b21ba45988113013a13e4096835b11e5044e56c86e9014e11bc1874035805a2b6454d86e915ae00d44c6849b053222bc0724105804e1bb207ac2fd096902f656a846f122e091c1b4809f95aa0f443348b3106062bb204bcad5002e11f4123846f122e0fec17080f5122e2b5400b847d08de091c1fd82e1070202ac16a823d09d2139c14580970102089c577811702321afa04bc7af04a900d6038802d15b22a6c3748ad714ee2b5401a8096813b2b541238b3108de018414340358156012c01a8893073e01540b180bb07a20ef445c8b54812f35e456b802d15aa14bc0058c7b05362b6454d8f2f1d26025c5698e0304da07343af81050abe34dc6a08a8912d21acc3558591119e39a40894097805a025c4f68ad715b22a6c3d6874d115e039204bc02d1caa148c70b8c7b05362b6454d81cd020a157c3558ceb012e14942ab85c51af225a416085ef07be3cbc749800b1da63c0c04f80bd18ca02743598cfe813f2b6454d8ad70f5a1d3445780e4813b33ac72a83ab1dc61d8463d827b03aa08145624071805a2b6454d86e915ae01c44c6849b053222bc072407195ae00b404f8ad914ee1ba42db87990e722a6c35e811b0e9205d40c7809d07ca057c56a80170156014c2448ad50702239403882bd00da06d423e824501ea10b208dcad515b229dc54d86e9060a299c450860f0e122cca07ac3d10cd22cc4576409d95ae00b456c809f031631942a08e1700160eac7718a770dd21e6410685ab0d52395456a8a9b1e5e3a4c7698d79084e03d42af8339055e09942f7896907be046c56b8e5515b21ba41068a770f3216ac3548e170316))) (q (ReplayFast.packedGroup 6 0x1fea02ecaa3139211c44fa86bb05fe04e4526875c807f002c56a8301003a0e7c01886ab09c2008431e80ab005a2a8c02a86dd007a1acc0168ad70d761af442f8ad500160074369880f09c2006c01d84210272093421d84dc807b0bac3868a91021100ee35589c908d6052456a830103f202ac029838109c2015400d8ad714fe1b7401681e1060e16d40c38477026e1ea4256831d035a12343eb83dd029a0332010cad5048a023200ec01b15ae1fb4016881712b628644368aa315aa00742f382dd0076229c3748a7308da26340be841514f2290c0ca80211496291c04988c50c92066c572403b95b2007401084f515aa138400d8ad701a200b416e85e70fda205c4ad8a1910da2a8c053817f099e1aec1b186eb049602443248195125e20bc0b88b5314d6094c210402180362b5c068802d0dba16dc53f86f90bbd007600d8ad70fda00b440b895b143221b40f9805715462b540058021114e1ba4539846d015629e411e8b2505d606ac10e801c80432b6456a802100f6002c0168381015600ec07780a08043006c56b87ed005a205c4ad8a1910da07cc56c8057003a02ac56a8ad906020e0400584e1003600b43598611024a00f41aa80ef10ee00c4084806d00421eaa00ec6ab03f21b7400d8ad70402088c316808e80372b5c00d802d0bce00741dc8ad9076e2a8c1e886e900ba192401f405d95aa2b4c04882470506027a01fc81715b2229c20e8a710cfe158a00ec01d007e04040dc403f805a2a8c56a801b0d56007456b803f114e0e0437484890bce020c53b87990b6e020418080c1098a153c3f7822b0dad00fe00d801d005a1e6402a8aa302fa002c56a8ad9164a12241c681010f9e036402981b2803b00b400d86ab003a2a7c0408ad700ba00b400e88a708ca05ec56a8a9f007e024c4f687ac807f006c016801d153e2b5c45385e7007e020a049c4e106021444098875680bb2b5c016801b003a01740494037806e2b52049c5e7153e229c37487ad1142116c096870b1665020e3748a770f3216dc3d688a10e721c2435e8b3280bb00b400e8a9f00361aac02e8081805a179c1d2817d1455017600d802d003a2a7c56b88a715aa002c01f830109c229dc2db80f301ce2cbc586403f95aa0c0400584e1003a1ba40168ad7114e006c53b87990b6e1ce4079874902ea2bca00ec01d0036067200ec01d003600fc08081c901ee03e40be83f2807f00740168ad500362a8c2f388d9074900de04187dd0959007656c80ab00162b54270801d05fe00b440b801b07022a8c5928ad712be179c14582d503da05d456986df0d761af435b824b10be16b44108763125e037c07287e50dba1e643d386d90e7221cc5368a5d08c5007656a8381001602ac010801d0125006e0168ad700360f441dc8ad91536229c3d6401b8156006c01b848900ba0e7c08a81c900aa2b5c44d834f0d721acc53b8136806f006c02e802d006e17742b0403781562b541c0801b00ba1ba40168ad7114e2a7c56a800b003a02ec37b8659004200da00ec01d0a1500de02a848915e61acc3e740218cce2c6c0c681910906035423e808107f226fa00dc05d0dd200b456b8ad5007e006c23f817b08ca029401b81c900921a9c1ea80a2803700fc0168ad712b62b5402e88a707021ba454f86ab0016205c0558021003600dc08a80a901461774220817d12422b4c0488609048e11bc31b80bd06b20f840d1402180ba00fc04b8020814b00b454f8ad7114e002c0558ad50702025c2328ad70cce2c2a051c11501560e042568085114e29dc4ab89991336210c1838926812f00b440b8ad712b61ba44538a9f15aa002c2ee87810882248456980910c120d4c1ac80bd006211f2010c02d15ae2a7c0558ad507021ba400580a31642025c0058ad5005a2a7c56b895b114e0e0440b80ab002e11f437480a305fe11e424380a515ae1ba405182ff153e005c3338af310f200840e28a3f0bd22b5c103841b0a8d025e04b8ad2814b13ac27484e7166219643eb899913361bdc5388a69095a210c233808512421fbc497886d07060d042a940a3953e229c00b80a3114e2a7c0bb81791616005c23e866709ba06340c882de81472c2c049caf300421acc261403f805a2b5c4ad8ad500ba0e040498a9f102e02ac08a80a90d5601b407a8049039200dc00584e10dd200fc17f8487164221b406b87e50e0a0374040813b0fce17a4072403f805a2b5402e8381012602ac08a80a900920724374814515aa00b456b805d114e02ac1c086ab01260454382821300da002c27086e90602028c04780a5018600fc12685eb0bd2088435d84cc828b05f41ea413b937e06340c48aae812700b456b805d0d56002c049848701ae2b5c005802d0d56017404988a7153e205c0558ad509c20e04374866705aa11c4569848b147e17a4052803e81af11040fc808e8127229c4ad80ab15aa2c941c08145102e2c9427081ed003a054c0ba81490876024c1fc842f0fde1bdc25b854d02760d3c50f81dd01ad051614581f90146110404740d7937e2ab202ec6dd00b9019638e822c80bb00b406b80550912002c56a8ad9164a036418081f901560e7c05180650062051408a810904021ae4359897b00b9051602a8489164a138405d8b0d036a1bdc276846b02ea1f5c3a485af1135035e06b86dc8233177435e85f481af2b643558ad50016) (q (ReplayFast.packedGroup 6 0x3a4c08a80ed01fe14fc27186c10ae2227c4a782cf01f2278c047411595a620144fe86bb15aa1b743c083191212204c5068391128e24ec18e87c51372269c4db808511e21c6c3378b5682130ee447e8ad48047008c21f81831595030e40288c4816f0aac69b8d40804339547008ad318c6149c010894d0da1008e0118ad080a30614271402b8d8239cc44f82cf01f1008e56b80230d662b2a011c6b303722b3456a8ac7005602dc02a8c7b1caa380463185410d661aac10c855f035e073467f8ceb0a4e253c29285cd0926164c1ef852f1a9a01442708ed30d723c0c6bc89e31c161f240738023159a2b1c0598345124e00040a1853c8047008c2ee80071d263b8c1ca848907561f3c30984571446273472e80f3113e23e477d8505075207dc4a5871d1dae03d469b82b080470154563839f0b36080402d810909122c9401180c2816f113c56340518d7a1aec0e08983149e20aa015c05100562b541808ac280a31acc565402b827601541cf8137025a073469b8e551c02318c2a080bd159a02b413285cd0d661aac10c8d410926164c1ef852f19fe33ac29384171a9a253401587c91c161af435d8c7b15aa2b1c56983011e0635e447b89cd1cba00847498931101e177442f897b0bae080407284210eca045405a80b706ce0142010c0e71da603cc1598e5518c62b1c44f80211dae03d415881210142049c228807b1cd239ca09dcacd089e2b1a09bcad5025a318c2a08d37017a02b45638301159a39547008ee3158635341328e690b9a35e40ce843f12d231ec2c983df00aa2b1c5698d7909122b5427081cd18c61aec35e8101045e3a4a098ca171382283439d87470e821c4411c412d8d762b4c4fe8ac7025a17543e3896b0dca1f144288a0c825b2b1c566812d0d7a1b7409f8ad313fa1e044f484950b1a1bbc0718a0d0e860c62096c6dd0f0201062448ad506020a440ac8040822b1b74084806b04b60a540ed4101875633fc7698f031caa2b5470086b90d561f3c675845704f6074207cc89112e6185c0cc81f7031614141d58efa81ef2b4c2a58a3c81eb168c4ed404195a627f44028a3d0d760e9c42886b9045e283412687c5061603940f086f1035a07fc2b28391008103ce4d781ca81df168c44f807a81cf39a40e1407b8c0a22441ca807a81bf1b2c48440418082129a054c89f036e02a2060c46101810376093801681af1bf4457853281ab0df4170837080cb1b0472e806481a32cfc04440cd8392167a061c6b9098501fe35e807e81830dfc46040bf93022b2a05ec0ad035d0196739806481773b8c7698e5f1ce6072c44f88f91df616e438e8ed715022aca058c39f0a7a0f8a043c1e911f2021a055ced7113e0082054c95100e9029e11a8e5c814b385c11a895d0c9e032a051c1270195028609383751215027e70b82090561025e7698ab31dae07ac23d85bf0a7e242c0838127042d024e73481c31ce6072c0fd40918a821cf2047c1b712a1023656c8a7703821072044c96702c9020e502803c81032b644538a99131a228a03dc1e91dae06640f5821a80f3282403ac8f91df614143028891072a3b5c0fa8ee707a50196769860514120acc00d405d9e061412029c1c90379014627089aa806f00dc0da404b831e0902018ce17036e00c201fcefb1ce6063c44882a71dae0192018cee31cd201c4360889f059e397473980308077178401d801e807b28a43a5803b8a462262018c89112e60eac018403786520cbc57140318c260842016ced30415008676981e6803b1e6c339401b9da63b8c1d58226802f11bc121400b80162b5c016801b077200ea005c01b005a2b5c00e800b030600ea005c02100162b5401680310bce2b5c355801d0da6006c01d8301002e0e0402880370d7a2a8c35d88088043005c56b802d003600ec0058ad5060205e40ab8ad509c20e04030823f0ca202c404489be8017002c56a8ad7005a006c01d84e1003a0c040108017020205f401e8031005a2b5c00d803b002e1aac080801d00a62b542f38aa30da6203c35d86bd10be00fc56b898f0842193403a8682807f054402a403d82de06d2018c017003a2b54005801b005a2b5c01d84e1007a00c418080208063005c018801c807b087402a80be80772b643748a7880630874055804b036a05f43598b36802f007400b802d0dba006c56b818314f1005e0168ad50016007436986dd0062006c56b8373007a2a8c2a48a790602008400b802d154600c42f3817d00362b5c36e8a7915aa002c2a486ab01020074369880f0d0e18f40da805d1152175c01d403d95462b5c1d38162806300c4016801d003600f456b88a7030601e2018c01b15aa00b401e8a9f00161b7456b88a70786007403c839f060200fc01080310c7900fe016801b15aa0074369803d02fa2a7c56b88a700f2001c1cf86dd0ed2291c525898d0d66203c335805514fe02ac01f89310afe248403d8741061900f656c801d030600f202ec6b30d7a108402e407b8e6a19740af8201160501b624487ce807b00b43558ad500160074369880f15462b6427080550dba006c56b839f01560c04018802100da17741d385d70d6605f4210805d007901b600586ab15aa2b6427083010042006c56b86dd003a0e7c02a80ab00d600c401686d3101e29fc0be803f123e17ac2f4887b0d6601740da82eb0006042410088bd0d26) (ReplayFast.packedGroup 6 0x6742978d4d15a62b4456b839f15aa0c0407e8e931e061bac00a8ed309c20eac06c83b90082166c05989030716201414780c91a6e04b470587c90cea039c47b8395139a3974079889f03d2012c00a83ab1da603f47498e5518c615045658cff04a2157c0d78e011af20aec010810903de2d6c2c983df15aa2b1c5698ad101f62b3406c819d0082166c481828f01921f2407383951c1614bc63d8d4d060202cc402839f071604b469b867511ee273472e80f3113e07a42708055039a3c0c1ae817d000e33ac0368ee308ae23e41588efb01ea034a025c02d009639a477d8e7311f2224477185a50031010606c8acb00aa0c04100810700de0b1a00acad116fe2b4c0108acd01f62b445658ad7021227f4563819d073e2b5418080fd0f021aec35e8015016617543e3838b092a1f1407b40158d722b4c4fe805515aa1bac2218041040209d44f48015011602c2096cacd158e067463d80210dd6318c04a857100a233ac64885f30a5904265638acd15a22b5c05140fd958e2b4c5688ad715461af407f4099958e2b4c07d8acd15962b5c01086eb0d7a03f42ee8aa30f0215ec0be809915aa175c0728001020e2b5c2eb85dd15462b4c35e8781013212540204107959601541008275164a201a00cc88d15a62c6429f80190a8a2c3423e847116e21372028cc63158e149c2b8805119d503ee5638ad101f62b542888a61020e060c5654107958e2b34568878100421bac221879681fb2b440898aa302c503ee568808915ad035e4b9861701ae012e0cc850500961c0c12440d787563bea054c1cd0cc500ae3e480e71cba00aa045c48915a60c2c12c824d011500860108ad68133110456c402180422b645688acd158e02640108ad115b22a6c53b874d01ae0392051cad901322b6453b8a9b01ae1d3407240998f7e26641a280e4812f2b6454d83b10d761af4218408995b229dc4f6808881172904506408995b2255c35d82f080c731ec0e980a280432b445bf802080bf03f4044402395ae17541a2402180421acc56840218042017c0118acb0a2200e44bc83c103c204ba02fcc630a822b2c67f82510abe06bc0e68acd15a200845638ad30046148c70b8e01012e13d4096815700be03ec0f681070152128425f8d79057617bc56a844f18f6115c355857119d6253c08b827b0a4a0a8470581b711ba1d2c00f806701160d5c0848a8500c6286411f853d013104265658ac7025a0ee40ae84f50d2a3b8c284850d07563b4c7818ad708823a4c72a8e691cba03cc739889f00ea39fc7408b391216069c19a844b02fa1ffa054c097077213d431c8ad480cf2b2c10e8b2515f618f4024817d07e5017e5698acd004600845688acb100a2b5c3748ac70f02042456980230a46385c6318541159633fc128855f035e380404b8acd00422b4409b8d79057617bc0e68ac702761aac6758527129e14944b488dd145231ec771850d094212ec56b8ad5060204b40ab84f51e0611047498e55084a39a402f8067047a026c43c81e1147d019e1d58ed31632115c360827b0151017e10e815d05fe1bd4217847d0116019c1ab805f04062bd4190413b958e113a09bc4f506ee2b52096cad701b5025e5698acd00422b445658ad70046036c7698ac708823a4c56a8e170a463804631854119fe09442af81af04ca17342f78e5507be0734374812d041a31ec0f684e108ae15c44a78493084a039c1ca8d4d01f60eac7818e691af21aac4f18ceb036e288c72e80c701e639cc07a85a1113e07d469b8096825b2b4c566802115a22b2c56b802301b60eac7698e170a463804631854119fe09442af81af04ca17342f78e5507be14bc6a68f03158e110474981cd0dd21e046bc86ab12d233ac212852701ce253c1ca89e3036e3974079889f03d2049c06380f51dae07ac3908505075207dc4a5871d000e1aec0618a19068a110c0ad80270f19049e67f85271596073447b8d371299042600380c31432110c082c15b020903b61d58ed315a620147818ee30c2602ec06384fd00ea33ac50180ae81b7293c18840d194ee2014563878f0dd203f43cc80db01a2076c51b83e91611008656886b302122d2456a8ac315aa2b340118ad115ae042401084e10756385c56985231af238046318541159633fc128855f035e0aec2f78e5507be09944b4842501ce2b1c2278c7b0dba144435e80ff1d263c0c1dc84cf1cd21bdc08a80ed0fda1aec2d28a190172103c01385b509ba0d7c0d8824d11d2053a08ac7430dba2b4c402878113fa1aec05b89b71346295c52d8a0d0cde27d44388a1d15ca28e452e879302d21f1c2398582816f1aec3388ad313fa1b744028781058a1f0c2c6896b092a06c450e87c5141a26ec438816d0f262512010c109169200845618ad480432b540118e1715a6148c0848d791c02318c2a08acb19fe09442af81af057617bc72a83df159a09944b48425158e2b4428886bd09c2113c63d852f1a9a2b5c07f8e931e062d24734808f0d5633ac0e680b713c6382c69b802081ff044c11740ed9dc63b4c6318541159633fc128855f04ca25a42128ad30a46385c70081af057617bc46e8a29158e0e54119801b1cba227c0db86c113c602842b88538811f2b4c2918e171af23804631854104a2157c0d782bb0bde09944b488dd1452395421280e7158e113c63d8f03092e3b8c35d81cd045e)))) (q (q (ReplayFast.packedGroup 6 0x7bc2e680f10b26385c46e8a29100a3c0c56b893103e62a8c0288e55028210941dc80191cd206dc03240a395a6380403a8e9301461384569880506021e04375862d0d5a134c4b289550772101420784dd049a204c2cd847113f22804059838b06c21b0c58040a389221aac1b640758bba2a8c5a188a50ef901360188ed300de138456581cd15a600542918e01159a14bc63185411a9a06ec67f82510abe07bc2e6802101e2164c70b88dd145200e44028f0315ae2b443758ac708821e3c0048a9b1d2639541d58425009a07b41068c7b08ae15c40a081b71cba01d43c98027074e02a43558ceb00fa031c04386bb143226340e086ed10e20f2a03acad315ae2b445668e55002a2b2c631854119fe094401086eb041a31ec2b88141036e397429780f1084a0eac56384411d26148c7008d4d0376157c0f785cd0b26385c46e8a291e061694355808719d601f4063404d95a62b5c5688039159a395454d8acb002a20140378ac70f02008402680270d560db40db8e5d00ea030c50c800702b61bb203acee315ae00e45668ad3158e1e3c568804d0f2600540048acb004e02a44168c630a8214bc67f825101e239542128a9b0756110474980311da6148c7008d4d0376157c0f785cd0b26385c46e8a291e0603cc44f80751cd239ca03ecd791445013600a8ad1159a2b1c037878100421bac355836d036e01340038442809b2b4c00a8acd00722b2c568806f15360eac0188ed3158e2b5c2208e930a4638042978c630a8235340dd8cff04a2157c0f785cd004203c42c98e1711ba28a472a842501ce0e54771861301a231ec26384e1039a3c0c72e80f3113e23e477d85b90e3a3b5c7348e731122028469b80ec806301bc5658ad3002a148c7008acd0a5e318c2a08d4d037633fc128855f03de173401080f10b26385c46e8a29007220145638ad115ae0c0437589fd01b6101437b807d1caa109407380a30d76013474986eb1caa2b4c24b80db1e061bfc0188e8111be1a74478403180621aac1b6407d95a200e4566806f09c200845638301027e01f2054c80510e62844376407d95a627f440287810632043c027cad313fa20143758319121228341c8894712760934584831d010a038a026cad30bae03940708618808b2a8c07f403f81d23954212403995a201bc28886b315a60084566801515a22b5c037803f060200e41df84d907de108c279840f009a2b2c23f83bf08ca25e40bd8a19164a20141b08293009e051c03e853d0ff2011431e819301822de41cc811e809b0134565403f80de0f24563801515a22b4c1808ad709c21d6c565847f0072148c7008acd0a5e318c2a08d4d037633fc128855f03de173401080f10b26385c46e8a290dd625e40bd8b671a6e382c0db801f1af206740738c7b080e013476984570ae219d447b80c71cbe03cc15980a91cd239cc10084ef074e07f4504803f1d262a8c07f40a992f63a4c44f803f1632040c0fe404d958e2b4c5688ad700de00841e48015100a0c04270875b159a1e0437589fd0116028c221804d0ea6059c4db85f90bf60e82051c78101162b4c3c9879b004e0e9c04c8319121228343768947127626e44db8b090979013656983010f021bac18c8909009a28341c885fb049a1f143e381e30cda18c4173871481331e0456987430ea62da435d80e314ae16341c18b4a809b013406f4039958e2b34568806f002a2b5c01c80990baa039204cc345124d01be04e8ad3002a148c70b8e01159a14bc63185411a9a06ec5658cff04a2157c0f785cd0bde2b1c56b8ad115b2110474980210dd6026467581cd0a4e253c24988dd145235e44f18e0b036e007c0378ad701122b42037cf0303422a6c7698e5504e2397403740998d562b42043cee31caa039c07980f5072a227c043403f9dc60eac30988f91cd200fa045c5950f6d01ce5658cff015101b60508e690d8101ae0f285950871013656988030c51005600a86b315a1005600a81b880970684769806e802b2b2c0be801500422b445638ad301f62b3456b80a3093e12e40ce8ad500d601b4565848909e2013424b8af30096016a036c06b1596073472a8c630a8233fc128855f035e380400a802115a235e415d81ef12d2164c1ef8ac715a603ec5668ad7033a015405185090a1a12bc25c84c118f602647498d4d0e063c0c771848909e20fcc02681fd1cd201b42b881411c161aac0158ceb08a501b60e384891922323c090812b0c7a095c039406b9cd20054568870301f62b4c5638acb159a008435e878115ae028c100862b0baa022c210813311e22034335819d0dd60eec1cf805500d635e4631854119fe09442af81ef12d2380472a86ab06da1f247058ceb039a06bc15d859307be130463d80991d263534781806d163200143608a23113e273472e8e7301622b4c40689fd12d61f1409840b19da60eac03d408b9c0200845638ad315a203ec5668acb15ae028c3c08015033a1c0c100813311e2203431585d5039a3954631854119fe09442af81af1af20aec0f789690b260f7c02a849f098231ec04c8e931a9a3b8c2448e69020227f44b587c510a22832037cee30756069200acad10d660052025c0d90a7a01bc59e4015802a06e2020c7810e461aec53780e2802b39546318541159633fc128855f035e38046bc82bb004204240f78b5b0b260f7c5668ac701f6) (q (ReplayFast.packedGroup 6 0xb463d8c630a822b2c67f82510abe06bc5638ad115a607345668ad915ae06841d58ed3002a3c0c2208e930a46385c7008d790d560aec67585ef0a4e0f7c4a7852512d21094073809303f639740db806d04f500b65668ad715a22b1c04b401b95ae2b44044400595a21acc56a8ad315a200545668ad70062201400d8a1900be31ec0168ad9092e13847698ac7004200645658f03039a148c70b8c630a8233fc128855f035e38046bc82bb0bde34dc5448b5b11ba28a40eb81d9165a0eac1dc812501361c0c35e8b19000a1aac07f8ceb06da3a4c0658e0b036e031c00f8e5f01e6227c03d8e691ce500c600c802d15b20c042888021165a0fba016cacb005a00c4016802109820064565867712f100c600d8ad1000e2b5c5638acd0f0200540108ad3100a286454d821f020a2312016cad100421bac56b801b004b2a6c138401b80361acc568401b95aa2b1c569801515a22b5c0108acb00361af40228e93004a3c0c2918e171af2380463185411a6e02f415d85ef19fe09440568a8916b623745148ee31caa1aac2128ceb06da039c0db8e5d01e6227c16780d701ea031c016401b958e00545688ad300360c040128f030042006456585231c2e35e47008c630a8234dc05e82bb0bde33fc12880ad15122d6c46e8a2902ba3b8c56b84c108821aac7498ceb06da382c0db801f01ce00c45688a9b0042131c2608ac7159a1e0400c821d002a2b4c4028ad70dd615f422485350d761af43e381b1054a07040b0858d14360e7447784a280633b4c1d5802d072a184c0638e69017500b656581cd19fe35e400c8acd0042318c56381df033a05d463d80050195009601080190036075c0ec8acb0a22016200dcad10d662b2c0e6801b1e063954631854119fe09442af81af158e2b5c568801515a62b642208e93159a2a6c00c80211c0214bc0ef80970d5605d463d8ceb000a15c408b80350a4a17342ed82a107be10940258e5d067a06da00dcacb08fe2b3456b8ad103420edc56380210dd600643c0821d02ba00545698ad5100a11940bd8aa50daa009402b806b0632279c376401995aa2b5c5688015159a00843758ad3158e00e4402893f15961af401680190fda29fc50c86c901721aec013805080332b1c010806f15a22b3400c893f159600e4569802d039a07b400a85231c2e1c0c0b585ef1c02318c2a0852f19fe094407888dd14522b5c35e80451d26067463d8d79093e13047818d4d1dc6006c563802100de2b445668019127e2b2c01c8ad3005a073400a870315ae13042918e1702d617bc7008c630a8233fc12880f111ba28a435e80451d26067463d88051e06353408a80b714fa29b472a86ab1346296c2128ceb06da19bc22f80e7036e01f472e80c701e603d444f803080373b4c22b85710282382c0db801f01ce0e5400d86ab19d500c616780d6805b2b4c00a85231c2e2b3456880190e062b1c010806f127e05ac2f78e0118c615045658cff04a203c446e8a2915ae00e435e80451d26067463d84c1100a3c0c6a6802d004e00c476981cd009a1fb450c88690d5639544378ceb06da109427181b701ce01f472e803e809b00840268b2906d901360188ed315a22b4c00a85231c2e2b3400c8703158e0084037893f02d617bc7008c630a8214bc5658cff04a203c446e8a2915ae00e435e80451d2635e42608f031a9a382c0db801f01ce0e5400d86ab19d500fe1ca80c701e603d40554031958e2b34010806f15a2006449f8acb005a009c56980150a46385c381816b0bde3804631854119fe094407888dd14522b5c01c86bd008a3a4c0ce8c7b093e13044028f03060235343c08497039a3b8c72a86ab084a33ac1b680e7036e3974079889f059e035c07a80c700fa324464784e30cb621bc02786ec805b2b4c00a85231c2e2b3456880190e062b1c010806f127e05ac2f78e0118c615042978acb19fe094407888dd14522b5c01c86bd008a3a4c6bc849f097213047818d4d026623c43558ceb06da382c0db801f01ce00b4037802100322b345688039002a2b5c49f8acb0d7a33fc24f84c10e060c04734808e805b3b4c1ca801b1432263c72a88790756049c72e8475018e03cc58c80ee8037006c093889f018e397c079401995a21acc7008acd0a5e318c2a08d4d03762b2c67f82510abe07bc2e6802100de03c42c9801515a600e44028f0315ae2b443758ac709c200c402680a30f32009c63d83a7003207b40168ad115a62b1c1d3804515ad00b6749802d0fda29fc50c80b90d760142016cacb039a14bc2a08d4d037633fc128855f03de173407885930922115c2b8814080332b4401c8ad3158e2b345658021002a2b5c0378f0318c615042978cff04a203c47008d4d0376157c0f785cd0b2600c402680a3004e1e6463d8ed3039a148c70b88dd1452201400c8e93007e2864376887510de14fc27185710282382c0db8e55003e397407380f3072a227c01688911cd239ca01fc031009a2b1c5668acb15a2008400a8ad700de00e47818c630a8214bc67f825101e238046a681bb0abe07bc2e685930146009c3cc8c7b00323a4c76984e115a6148c70b88dd14522014771849107560ee41b68e69140602bc01f40518dda0d7c2da88e90362108409e814e80332b4401c8ad3158e01bc2708acb039a00542918e01159a14bc63185411a9a06ec67f82510abe) (ReplayFast.packedGroup 6 0x2b1c18481d9008e010c6a684b3013e397c07982b30c2600dc4ad81131546177428f86bd046100f635c8301009a101201cc7af126500de1d58e9308663c0c05d402595aa006c01083b911f9007e2448ad50042001413b8ad1158e1e0400d830106fa00941cf82790ade27bc55181590dba0a42009c0130d662b42009cad116fe00845638ad506022b2c5688acd0f02006c002837d0dba004c13b8025091209e4148815913dd004e5668ac70a5e385c0028ad506fa00841808c630a822b2c67f82510abe2b5c6bc8ad100363b8c0e6868b122e3c0c0278ceb0692149c4a7852512d206fc01b836d140a005401e863f007e3a4c34d80131a6e27143d789bf1a9a01a403988f71c1a08d400f803901ce03cc44f82cf01ae39a4739889109c2091c2378e7f1d0218dc20087e30e5d00fe568803f0dba2b2c3c081130bba205c4ad838d0bae297435e80e5004e217c24a84cd0fca0de40cb8921049a24d44928b0915ca038c5368579041d00f60108005006e2b541be83010086089201cce5d1ca900de0108ad50602006c270849c805b318c1558527129e355c00289d500e2193c08e401b80361acc568401b95a21aac00d402b906e20c42c0401b959600842898acd15a22b540028ac7033a245c00d84e1048e11bc1e386b9005609dc083839f04f214f41c680d4805733fc6758acb039a00842898acd158e14447818c630a4e0cf400d800508de2b5427083b9003a35e42a082510abe253c29289691a6e067463d80cb1c1a16f41a485cf007a1ae41d58247164a0df418080c5007600cc0c0802d0c7a01240888e928037001456a8ac70042144c5668ad115960df40ce83010d72006c13b8489073e09e408d8ae112c6080413a84ef009607fa00dcc6319fe33ac29380210a262b345638ad10dba144419e8ad50a5e34dc35c878101163c0c002837d0a1a14240ce8c7b060200ac56886bd0d761ae45638acb15ae1b7400d80050bae0d8c4ad88170bba0e3408c885f01ca1254522867914ba080401387e506f2145c49a892510d60bfc1268ae509e20ad452b858705e900ae749802b1c06201473485231c2e35e46318541159633fc128855f039a33ac293894f0a4a25a41a485cf1caa0f7c56a804501ce2b5c0108ee3000a016427a821d02ba00e401b81fd1216150c29d8875021900de360889f059e03e47398e5d046a032c6488c8f024204a42708247077211bc19286950fc600da015ce171af2318c2a08acb19fe09442af81cd19d6149c4a7852512d20d242e78e5507be0114073800515a22b5c7718e0b1c3e029472e80f3113e0b3c06b80f500a239a401540599c2e35e46318541159633fc128855f039a33ac293894f0a4a25a41a485cf07be039c5688ad7158e353403988f71c1a031472e80f31ce6227c16780d701f203d4050800680a300146318ac7111a028435286fa809f1aac568404d9596245c1be87af035a08ec32a8aeb00c2106420f888a80972b2c244838d02fa0d9c100805b0985011656581cd03aa1cb40dc838f1c1900fe54a801a804300845664039819a2b2a018ce9300f10096002824f158d008656b8ad115b22a6c56380210baa1efc01288ad01c9008656b8ad115b22a6c56386bb0d7a0082012cad9083a29da010cad9068a0884046401d8242037200cc46f0479005670b8082800f35342978268800b2b4c00a85231c2e2b4401080071af238046318541004a34dc05e82bb0bde0014563870300322b5c28886b3159633fc12880f111ba28a400e81b71c16387c2f886ab19d6046474984971da63c0c24f84c103da2b5472a845701ce397401c803e804b2b4456b801900421bac012401995a21acc56980150a46385c5688021000e35e47008c630a82006469b80bd057617bc5638ad70e06144408c8e931e0613045658cff04a203c446e83ab145200c456980150a46385c5688021000e35e47008c630a82006469b80bd057617bc0028acb19fe094407888dd14522b1c56b87030a222b3435e86eb02323a4c4028f0309823b8c4fe8e55084a1aac0738ceb06da06dc72e80f3113e0b3c06b80f5018e00e46488c8f0cc2006c04c4031803a382c0db801f005b3b4c7718e551cba08da00ec02116520db200dc9650039006656886b31caa2b4c00a85231c2e2b440038d791c02318c2a08acb19fe09442af81af057617bc5638019039a2b6456687030d5633ac293894f0a4a25a446e8a2915ae3c0c2208e93084a012c72e833d036d00665688ad70111001e56886b30042006400d8b2d159601145688acd006200b435d801514322b4c4028ad70fda006c563878100421bac003878f1536263410f8afd018619bc01381c106be1bb44b28955105e20cc1e5817307fd01160928ad4805b00c400c802100362b1c5668ad1005a0efc0bf8ad4805b001c3c086eb112a00b2018cad10d66008400c801b165a011456980150a46385c0108019003635e47008c630a8234dc05e82bb0bde00145658cff04a203c446e8a2903da2b5c5638acd15a211042558e93005a3c0c3558ceb06da382c0db801f075600c47698ad51caa115c72e8039018e021a022c12515a900e656581cd19fe34dc6bc8acd18c62b1c0658c7b033900d672f80868063112452780cf01c900b656581d703b2016200dcad100421bac56b801b004b009456c401b95a21acc72a8ee30036))) (q (q (ReplayFast.packedGroup 5 0x1002006c1f1026a0c5c4cb800d120e25544fd89b116ae1c6a00aced3078e00440048e55005a006400a8d3701e60e543c4889f01ea005a00fc14900ee1002008c003000a24cc01c831709a6004200ec7230e56000c4be8ad10d7a1aec56387971596009c3cd879315ae29fc36e878114321d3c4e38041027e007c40a86570f1a241c43f87ba8013000c50c800508de1384123830106fa2b5c5638ad10f021ba44c684bb00660c94221801d0c4a009c48386ed00120ada010c005048e0c040018ac30772231c4e2819f0ca1004600880b50451007e370858a803b04d44028029063e11f41fa401998c6149c70b801b127a233c387800518c6007416c8940802f073c1028017003207da00ece17014d00660c583ab00310056734801480371504128809080333bec02e40179e06066200ac5e50385004e4a785248013055400240078d562b42001c00500422b5400180070012001c0098ac7013a2b2c5688ad50042001413b8acd15ae048c0ce897b02fa041a004c39f0add001e1ae8c630a82004c563809d159633fc128855f159a002472a819d18f62b4454d8d79000a00840018ad508663c0c1be83011d26385c6758387039a149c4a7852512d206fc1ef800700262b4454d8ad714ee260c3fe88af115a0392003ced309c2091c1d583b9006611bc69b833d0fc6060400e81d50ee6019c03180071c1a031401a4009959a004c56b8ad500420c04002837d044a02144ad8ac70bae229c371881715322b4421f838d022617743c08009148a2b2c3c9802701ca24d4492852b14220de2001c0150006004c01084bb097e0014017401580262b3452780211306144c5688ad70d761af458b400395a21acc0108013000a2b541be84bf006600540108013000a2b5400184bb094200640334015958e2b340098ad715a2008c5278ad113d622b40724003887e385c6318541159633fc128855f03de008456380130a222b5c6bc8969159a395456a80151a6e35044f18071000a0df425f8225010a00cc19283ab1da6144c0b581bf07be067463d8ad10f0214bc3718d4d1e0612ec2508ee3003a006423780170ae219d4466800311ee052c11a82850b0a397451987430ad203cc58c84590fbe39a45298e730061005656680210a262b1c0098ad715a2008c53b89830ffa22b4072401380261acc568401380261aac568401395962b3400f802500420db45658c630a8233fc1288013159a14bc0788e17140a157c3ac81af0582173c00a8ad509c20014123846f078e34dc0e683b9003a33ac00d8e6915ae2b1c6bc819d18f6032c70680c50076039c01e8d7915a20eac56a802109c23b4c771800518c6) (ReplayFast.packedGroup 4 0x2ddc56a80750772091c270837d056e0602008cac70bae2202006cad1000e2a8c56b8003158e25f42eb86bb103e1af409c89b30e250026100897a800f2b5c5688003000e2b64374807e800f000c56a8005000e0c041be843f017e091c23780090d72004402b8413118e0034204805280232b1c0018ad5000a2b4400380b3021617542ec842115ae2864237837d0602091c00480e501d62054483878d106a0adc006c00508de138412383b903010026002800314322b4456385d90baa108436e87810d7612044838997044a26c4042851c800f2b1c2cd8ad10f2e2b2c0138ad5060200141be8ad70f02000c0048007001a2b440018009092e001a006c24709c211bc11283c7010a00340088279005e0f140ff4011943226b2006c02b000900265bf8ad0800f00145688ac70b361e5c565891704022b5418086b9048e1384237800704f2042c05a889d003e07c2003c0051c0611bc56a84e1048e318c2a08ad1158e166c3cb8cff0036157c0d78d7905762b2c0e6800719d6025400989690b26009c0ce8c7b0a5e0c041be8e9315ae385c46e800d15ae00142378ad515a22b1c2cd87971596245c0138157002200740048020801b353449e88cf0e1e00540018ad7143200142378ac715a21e5c56580270dba1e044be8225010a00340a4843b0772)) (q (ReplayFast.packedGroup 2 0x1acc5654001800a1a2c000400795a2002c3598aca80032b345688ad7000e003456386b31596175c0018081000a11bc0be801115aa091c27083c70d761af407287e90002217c001895f0e49000600480550002001400782e106fa14f41cf81ad0fa90046006800508de2b4456b800700222b1c0018081134a) (ReplayFast.packedGroup 0 0x566800715a2000456c86e9000601fc56b40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800001080000080080000000000000000a0084000000410200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800001080000080080000000000000000a0084000000410200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800001080000080080000000000000000a0084000000410200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 58, 86, 91, 101, 103, 171, 183, 207, 212, 235] 0x800001080000080080000000000000000a0084000000410200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
