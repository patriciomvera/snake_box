import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x173ee02a0)) (leaf 0x1101b9)) (.fork (leaf 0xfa1742d81d) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2344580d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c456831) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18ff1862e)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16625449883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc31853) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2c45788f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d877) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x19222424809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 55 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1548f8)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10915f) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437869) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433829) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4d81f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43a869) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xea15429815) (leaf 0x6604c)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c632c61883)) (.fork (leaf 0xea1a432845) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e2644b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c69853)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1528f4)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x116a2b)) (.fork (leaf 0x19e2444788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x1722a452889) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x63e)) (leaf 0x118a2f)) (.fork (leaf 0xd219431845) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2644a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1c629c51883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043c841) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(finish h)⟩,(conC h 11 (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15687c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d639c71863)) (.fork (leaf 0x14224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c234467891)) (.fork (leaf 0xee1d439833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d21e434865) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17a2e45a835) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc48831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be344678cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc4c839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x176ee65ca)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1be35c6789f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1622a453889) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc33837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b9)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619c31823) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16626c49883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1de2fc578a7) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c48821) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc53837) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1558fa)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842f851) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c434851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2f45688d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a432829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2cc52835) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0x129822))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1822c4578a9) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee19c1b827)) (.fork (leaf 0x1822e45b899) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1538f6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d81f) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d22e454889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021e43b875) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xb215429815) (leaf 0x5602c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x18e31461883)) (.fork (leaf 0xca18c22825) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635469893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1da3446684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x15787e)) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1a228448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc29833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be27c4781f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104a07) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x18620c21803)) (.fork (leaf 0x17a2d452835) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b235462855)) (.fork (leaf 0xfa1d42a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c456891) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x123816))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722d454839) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1518f2)) (leaf 0x17e2f45d89b)) (.fork (leaf 0xba1542681d) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2b44680d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be33c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10d1a7) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1dc39867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2b5)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3a472865)) (.fork (leaf 0x16625c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x10e1d1)) (.fork (leaf 0x1e61dc39853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1181f5)) (.fork (leaf 0x1622bc4782f) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xba1340e80d)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 2 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x181efc2a8)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x10c15f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2c45688d) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1be27c4d897) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e434839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x79072)) (.fork (leaf 0x16a2cc52895) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219422825) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xced96242))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17aeee2a4)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x2023846e8d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722c454889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3646b897)) (.fork (leaf 0x106a0b) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4e01c)) (.fork (leaf 0x1762dc598a3) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x202304588a1)) (.fork (leaf 0xda19431825) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a25449815) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1e23bc738af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6585b)) (.fork (leaf 0x20220438841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1887092ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e234467891)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a432829) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12620c09803)) (.fork (leaf 0x17a2d452895) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21d432835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426811) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1942682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623c45883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822e45a899) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1776e75cc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de33c6384f)) (.fork (leaf 0xde1ac2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d22a453889) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc33837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bd)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe61ac31843) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea39462865)) (.fork (leaf 0x1a62cc49883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ec35863) (leaf 0x120810))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14e29451883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be3746d85b)) (.fork (leaf 0x2022043f871) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xba1540e815)) (.fork (leaf 0x16e29c4b837) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 56 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1857032aa)) (leaf 0x1161bd)) (.fork (leaf 0x1021842e851) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61dc3a873) (leaf 0x12689c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1da2f45682d) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2e45a895) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc54831) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x101147) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722dc54839) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e6f52a6)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2781f) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021e43b859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x5b036)) (.fork (leaf 0x1e62dc598a3) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a631c61883)) (.fork (leaf 0xda1a432845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de39c718c7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43584d) (leaf 0x121892))) (.fork (.fork (leaf 0x102145) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7a0d416825)) (.fork (leaf 0x1822e45b8b5) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18bf102ae)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61dc39863) (leaf 0x12781e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d83d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1322240c809)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1a433827) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023f4768dd)) (.fork (leaf 0x1e22c456891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2444688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xba15426845)) (.fork (leaf 0x1722d44c839) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x151872)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x19e32c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2b3)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3a472865)) (.fork (leaf 0x13625c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xee1cc29833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x17e2c45782f) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2cc53897) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1816fb2a8)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c437851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2c45682d) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e434859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x6a054)) (.fork (leaf 0x1e62ec59893) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c634c61883)) (.fork (leaf 0xea1a432825) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ae2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xf21d439865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da3344684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xce595242))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16a2b4548a5) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xea1941a825)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17a6ed2a4)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023846e8d9)) (.fork (leaf 0x15e27c4888f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d22a452889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23a473869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c63897)) (.fork (leaf 0x105177) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x101153) (leaf 0x87)) (.fork (leaf 0x1e62d459893) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023045e8b9)) (.fork (leaf 0xda19431845) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61cc29833) (leaf 0x128820))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c62cc51883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x20220438861) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 57 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1568fc)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd619c32863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c234467851)) (.fork (leaf 0xf61d439863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11620c05803)) (.fork (leaf 0x1ea2e45a835) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b43282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x13623c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1776e72a2)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1be35c6785f)) (.fork (leaf 0x10f18d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124898))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1722a453889) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x20238460881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2bb)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a626c49883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39853) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61ac3182b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 56 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x184f022aa)) (leaf 0x10f1bd)) (.fork (leaf 0x1021842f821) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2b44682d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21c434865) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2402803004003004)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca19422825) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c63867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac2682d) (leaf 0x122894))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2a4538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x620bc1682b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 60 6 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17def42a6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1be17c2d81f) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10616f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b234464889)) (.fork (leaf 0xd219c32829) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021e43b869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x5702e)) (.fork (leaf 0x1762dc59833) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0x1ca19431845) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1a23344684d)) (.fork (leaf 0xe21b435865) (leaf 0x121812))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1578fe)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac32863) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0x1e61d439853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b435863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d86d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12222408809)) (.fork (leaf 0x17a2d44a835) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1aa33462845)) (.fork (leaf 0xee1bc34867) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ea3646a895)) (.fork (leaf 0xea1942a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1822c456831) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0x123896))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2444688b) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x20230440841)) (.fork (leaf 0x1f22e45a899) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x176ee62a2)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc35867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15229c52889) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39837) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e460881)) (.fork (leaf 0x16e2d459893) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2b7)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239452865)) (.fork (leaf 0x1a625c49883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15587a)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f859) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e6394718c3)) (.fork (leaf 0x11018f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c436851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a432849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e26c4b81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19a324628c3)) (.fork (leaf 0xda19422825) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1622bc56831) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b8a9) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x153876)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2d84f) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d22c454889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0x10c177) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215429845) (leaf 0x4f01e)) (.fork (leaf 0x1762dc59893) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xea19431845) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c71867)) (.fork (leaf 0x1aa25449815) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61ac2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1e23bc678af)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x130830))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x188f0a2ac)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xce19431843) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e63ac718c3)) (.fork (leaf 0x16228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e234467851)) (.fork (leaf 0xea1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0xde1b43584b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b859)) (.fork (leaf 0x102a03) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x14620c11803)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d432835) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x110a1f)) (.fork (leaf 0x1622b454831) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x152874)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2d84f) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15e2444788b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e638c59873)) (.fork (leaf 0x1622a452889) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3646b897)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bf)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac31823) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61cc31853) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x120890))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16629c51883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba36c6985b)) (.fork (leaf 0x2022043c871) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x185703604)) (leaf 0x1171bd)) (.fork (leaf 0x1021842c851) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224447889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c64851)) (.fork (leaf 0xee1d439853) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1da2b44682d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822c457831) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b43282d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x104147) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11e23445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45b899) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 60 7 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x154878)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c43786d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45288d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433849) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1be2844f89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021e43b839) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc59893) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a632c61883)) (.fork (leaf 0xda1a432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c718c7)) (.fork (leaf 0x115195) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b43582d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x103145) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18c7112ae)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431823) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ca38c52865)) (.fork (leaf 0x12e25449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1622bc5388f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x15222414809)) (.fork (leaf 0x1ea2d452835) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422644a889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b448831) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xda19426845)) (.fork (leaf 0x3703e0600b91682a04c038) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 92 [90, 96, 84, 76, 124, 28] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x313c48d4395946628d41584393924e248415b439191822b6c489438f96ae2e921c6c603124e23aa1c5c9a318a226821c4c9f513fe2ec21c3c58b16d22e721c0c9ab07010e161fe83e28707091c4c28381935e0ada1bfcb9b15321d521bec6f9146a1b521bdcb9b0eb630f43aa43798246049415a436392922534158424797462604123898486bb0d741b182b486ef410482842f385e63a2a1bac2f31d110dce1798e8686e30bcc742436f85e63a0a088c1111b410d860888d9e86bf04446ce43598222366a1a9c1111b310b8e1718d9286a30b8c6c8434f85c6363a1a5c2e31b190d261718d8a85cb0b946ba434785ca35ca19fc2e51ae10cf61728d6e86770b946b6433985fe344a19bc2ff1a210cd617f8d0e86670bfc686433185e233c217bc2f719c10cbe17b8cde85f30be4669430585f23342176ccc3060a0bb465a432d860a32c2194cb8f0cb90c965ab8323911629ca188c3f507c50c2e5cd875b185a1d62183c6f30eb10c063af86e30e7101f603e82ae85f704645cb42f59d3a223474f42f39cfe000474041c5838a2e6a177c08901010bae51b8a3905610b966b482bd1ad50b8e6c38d8902ef1bfc5cd81770e022e7216fcd7717c235e2088cd95059a365a080cd3d020234fa005c00b1a9e34f469f82df00160bf417f8d4f0222340c6898d25001635446968d3685bf345c5ec8d18822334fc69e8cf917a233ea005c30702220bfc68a82fd1a0e0bec67b82f719ce0b9417182eb05de0bcc16f800b209e413463b400b8016321216fc2df19250bce1798c9c85df0bbc65542eb85d632ea171c2e319950b9617a8cd882230bfc17e82f105ee0be46948d2b1a2e34646898d031a0a33e467d8cf319c2334c08882ed05ca32cc65a8caf194605946504111998632f465f811106010c1e6968d3a860b0c1464f82b919410c161728ca286031a8c5cb42ff9a120b0468542fd85e20bec67a42f185fa0bfc17882ed05ca33146638cbf196632d46578ca302a2328217fc2f919a90bf617b8ce285f70bec17c82f519ad0bee17b8ce485f333340018cce85ef336c15d8cdc85eb0b8c1788cc885c70bac1718cb885d70bbc1758ca885df0bcc1778c9a85e70bcc17a904d209631d217ac00b19050bce16f8c9085e30b8c1768cb685c70bac1718ca685d70bbc1758c9885df0bbc178904b209231ca178c00b19010bbe16f8c8e85db0b8c1728ca485c70bac1718c9685d70bac1769049208e31c2176c00b18fd0bae16f8c8c85cb0b8c64a82e505d641148218c6c85d7002c63d42e585be3222171c2e305ca411c8228c6e85cb002c63e42e399160b7e5c88c8680172e3463c40098012309400542dd8012308c00542db8012308400542d78012307c00542d58012304c005400780122fec0054005800a2f0400342cd800a2efc00342c1800a2ef40034003800a2eec003400180022ee400142bd80022edc00142bb80022ed400142b980022ecc00142b797262e3c5d642b597222e345d542b1971e2e4c5d442af971a2e445d3429f80162e14004429796f6002a148cb7900150a1e5b8800a84fb2dbc005427796da002a139cafb001509b657c800a84d72bdc005425d95ea002a12cca150015094e509800a84a3227c003424d913a001a125c89b000d091e44c80068487225400342419126001a11fc891000d08f642f8002846f216c001423590b2000a119c85500150876429800a84371c6400342198e2e001a10bc715000d0856389800684271c4400342118e1e001a107c70d000d0836385800684171c2400342018e0e001a0f8c6d1000507ae344800683d31a1c00341e38d0a001a0eec683000d07463408006838719f400341c18cf6001a0ddc679000d06e633b8006836f192c00141a78c8e000a0c7c645000506363218002831718fc00141898c76001a0c3c639000d061631b8006830718d400341818c66001a0bfc631000d05f6317800682f718b400341798c56001a0b6c629000d059e2f9800282cb17c400141518bde000a0a6c0070bda00120a4c0070bd600120a3c0070bd200120a2c0070bca00120a1c0070bc600120a0c0030bc2000209fc0030bbe000209ac0030bba0002099c0030bb60002097c0030bb20002096c0030bae0002089c0090baa002a087c0090ba6002a086c0090b9e002a085c0090b9a002a083c5c7001104162d280088207167c00440ff8b3a0022076c52500110396214800881c3109c00440dd85fe001206dc2f9000902f617b800481770bd400240b985e2001205bc2bb000102d615b800081670ad400040b1831e0012057c18d000902b60c480048157061c00240a7830a0012052c1830009025e0c0800480ff05f4002407d8292000203dc145000101de05e800480eb02ec002407381720012038c0b7000901be05a800480db02cc002406b81620012034c0af0009019e056800480cb02ac002406380fa0002030c0770009016603a8004809b01cc002404b80de0012024c06d0009011e0358004806301a4002402f80ce0012016c065000900ae0188000805300bc000402780560002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17c467e464395462a9c29988d70bf119061128be3045118fe5d1840310f2262231ecfef15be3fc21b2cef106ca3bca2f7c2bb0bdd18ee71487e51c5518e67a089b11e8518de3b881f5056e001415a46359cca0aac73146339c6e38e47148e2b1c3a2fe470a46319de224a4779462f8f9e2e72316c3e117aa0faa077cb9501e22f4c077462b9082202a314c6951015188640e880c80bf017c3108b968bd70e4c2f582b6839b07345cd462782e605c45ce883b173518965958b251761188e1f38c0507c112ee57285a31545105e4d689a917610ed658c894b17450cde5ce867107690cc6286819709b10bfe45a85ff11cd0aae5cf82ff055621145cd42ff90922e5a17ec415082e2e5c178c6710d750b9625d8ba485c72e6c37e854c85bf05842a94111877626c45d14101857217e207ecb9d0dea1f7c3e940d392aa2544158400b85be188c08882e305ee361417283370662002c17882fd05fe35946a98d671a2e34b407e8d171aa633a40698b9481fb33c468281011a32345c6aa8d5319f233ec07e869d172d04066898d011a22349c69b81011a950cc61988d211a5a34d219bcd2d066e34dc6a6800b1acd188e6d18dac85bf37046df86231b5e0b7c6d8462385ee36041a88361068f368c6d542f7868e188c19a8d4d05ee0cdc69c46239ac60cd46a38d3d1a7e35846aa8bdb1aa50cd617b8d2d1a690be61768d1c85ef0bb41988d2285db0cd4311862505ee0be430782ec8c4b17d467746238be233fa307c60f172e32f43108cbe8c1f32f402f8cbe8c1739c40038e728c133aac0028eac8c0f3ae44558eba8bf717ec5cb8f7b08363df22fdcf7b141e3df22b8cfe515863f9a22ec45d202215c4807445d88ba2e922fbd03105ba40ca19cd039001240ea19bc3311a4e0ce42f882fd1a050cc619b85f70bea0cc22fbc5f11a0117d66748b95012a33aa2f9cb9d0dfa20ec3eb45f199f2028467d43d5973a1bf441d83d48bdf022c04045ed85820ad22f5c87311dd17a64f885e793de2ec22f2c5711602157a2f1c7e10fbe0e4a2efc0010612177a2f0c6530caa2e545d1856d07f20b2c1d445df85920afa2eecaab18b22a92255cfc909563f2a2edcb9b15ca0e942ed88870bb1176e2d189128bb30e9415845d797361d542e88189056d17562e787f50841174e4bf8ba28ba32e6c2a6820b0ea9173e3fb87fb072517365cd884b0dee15322e4cba51626317c58d45c780ca01a4111455b8ab62e922e2cb970d2a170e42086ba8b832e945ab8a2b162516f65118a25056116ee39a8b988b7307dc0fc82ae8b6f2cb450d8b1c8b4f222c4d245a583f202022d1c8b9117e0ac22d0c0c5172d017e311805f1735167e272843d08dd167624c849b05691136227844d055d137e26f84e9175d166e5078b968b332e8c43c89e512a62cb42c9459597462614625898683772e5c35f81bb0d75164e4c08ba28b1f15b421d856087ff26941ff899a8b0b098c15a4581812603c22bec295101915967e48a891f95154e1118bcb044d153e0ad840c8a9b1d445cd454b8936056c23a4549859a126c0ad81ed032115163be877917610f364b583cc806b00d45ca45438f2e1e542a0c8ad05611176807901108ba2ccc5d1453f8eb230a43ab453d938226ec15b453b8dca293a29ccbe5039514de3f78bb08a6b2a2c5478bb08a6728bc51682b08a5f37746f9452d9c52099c715452b940a277a1e9cb9d0dea0f4a294c6650fa9149e5ab8963111214964d28c31133d047608e8b968a4720545cf41b983720ada290c9891745147e21d83f08a3b222c57583fa8a3710d42604519934a30cc4d1451789622eba28acb9b039e2f9c0e4451194ee313c53d450f8df60f62283c6df0da9140e37c8a7289f726e45d842d79ff20b5c7fd43ff83860ffa27cc43b0abd13de7e48fcb152a2a5c15b44a191162d5c250411f972e0a8c08f44f1823e2e5a276c2b710e6262208ccb97179e0462050c0a10ce62e5a275cf151e51139e57288a7154d13767c482d51f15134e5728aae898b406c26244d18ade1562265c7d91739132621d8556885f10bc81244c5885e408a1d7c3af1745130e5a88b471761121621a8484898315b42af44bb8abe2fd42aa44b98d8230a436144b797321cd41088732894b29d46358a7888ab2d5c22a4427884e2e72250c4231335121e2b9855a890b2e942c483f0884b2d8c21243af875a30041d7448395ca2a9a240c83308fb1d843ac44679f9212747e5445f97321d0439a445da01e15f4808445b923a30b448d44559116266a229c8e718a62392228c9bd176110be80f82db204110b656088a7154d10ae3d187a1056110a61ca8b12884f2d64212c6fd0f9d108e4b289630561073e0e78b9a8843248c4928bb0883f07a415b441d910a244a206c473180211d21f8cba503f60fc2203c9a318c226721ffc251056d0fee48a8c5312250e0e1c18ba287e315bc2ae43d9872a0c921ebc841101d0f565ce879907a72d643e743cd92d20ac21e5cac107932b941e3c8a7154d0f0e3cc8ba48143028433a8b9c877f15645d243b9914621ac47343b788de11dc0568499056909064cd824113410ed65ce8b5b0f9d096e5ce816904b50e965cd86f90ea10e8e15e86dd0da90e86444899a873f268c62889a0873b2d5c4a5899a839307245cd439b80122b9c5a88b8287331fcc1c94397922e) (ReplayFast.packedGroup 6 0x386231ace031c3d183e3078df286770cec6e746099b6a373a1b7c33b1b910d3e6da8dc886670bd431a8ef885eb0bd43048ee285eb0bd4199834f06de3a5217ac2f51d9d0cce38d83330e46396a38dc7190e42391238cc7170e3a38c238bc65f0e36386a32fc65f0e32381232fc60f0e2e37d231bc001110e247446688648c1f0d4c3078dde86a70cec1a98dca85df0aec177433b86920cec6db4621973e065c3108b988bef1db40f686368ae32e7c42086911015141e15e8a290f42141a16ec82705ba27c45648b3d16fd1176428882e865b284432f42ad96ee2002054c2ad01510bb61768d43065a17dc6ad434985da0d242b88d4485af0b5c22e47258e4a11723b2cfc71fad1d867e28fd68eb73f1c7ea47599f8a3f523abcfa51f6d1d567d28fb48ea73d9c2f847519e7e3d523a4cf3d1ea91d1679f8f528e873cf47a947419e2a3caa39fceed1e051cf67778f028e773bbc782473986e23b62179ce4f05e51cde72882f28e6b389c71d47339c4a38ea398ce271c791cbe6fd8e0e8017002c6f54729801637a2176c72905da347a394cd1b1a650ce6814833886c3409c19c4351a05240b21a3d0272059031e0638dd2865f031c6e8400b818e002c6ea42f7865e36e2063c729068e0d841a880c705ee360a394c32f1b791c9e1978dba867340ac19c442fa03a10ba22ed00b08b9191e803864685af3f8c16b47259fc20b5a2facfdf0be917ee7ee85f48be33de42f843759eee0dd226ecf7509ba17ec7c144dd89ba3e4231acedf0c130bd476543719d360dc21afce9906bd0d6674b83588c0f3a4c1a742f586de181c3048e9105ea3a82304c6091d5d181e3038ebc85e73984179434b9cbe0d2a19ece5d0679182e72c833286df1c8c1b7860b1cae18d4733460b8c1639d2391ce410e4338b438ece170e37380438ccdf10e2f376c307cdc706a70cec6d943499ab20cb219dc5f70c1e0d4c1a48d7b1aae0cea307cda31b4917de6a085719a3634ba182ccaf06090dde656830486730ddc19c85f7206d0ce619c903e86ef0ddc2b885f7206915c619c903c85af0b5c7fb85711fd90b5e16b90008beb17d47fa85711fd517d616b8ffe8be317c42fd8f868be313747ca437586ea17ec7c2437589ba3e4a1b9c3730bf63e021b9c4dd1f1d0dc61b8837305ea3aa21b9c6091d6d0dc63038ec486bf0d7c1b882f51d4d0dc63048eb486bf181c761435986b20d7c17a8ea486bf182475943598c0e3b021a7c34f06b20bd475143598c123ac21a7c6071d7d0bce179834f0c6a39ba1a7c60b1cf90d2e1ba834b0c6a39b21a5c60b1cf50cf61b9833d0c6a39aa19ec60b1cf10cce1b883330c6a39a2199c60b1ced0cbe197835f018e35fc1a7432f9b4636a2196c32d06b20d2c19e8d7c865b368c6d34305866617c42fa832f060a0cb43074715808a2e521dac56f0afe15ec1da458b8b16169a2d2c2bb013e16920a5c2bd033a05bc0a54657800222dc44388648c7f0fe431f464f8576195c32740818576021c040471395820f1a2cdcb9f108218a220dc7130836166a389c9cd07cd1c4615d80c1013e020227ccba50ada13e2387c2bd0a0d153e24d854e8b6f16dc5d2470d93fa282c50485a107d100260048b828b9716d4553430186022e621bec2bd06f914263b681ed1aaa354c3638637026e2e520c8c5090012104c2d985ca82d70b3424d816b03a6056c0c84559974a156208cc119023912062408b9a8e17203c5cf40bf858202fa384c755173515762ae8ba48aab15545d2455f8abe2e92383c7d717391c163e98b9c8e071f545ce47018fa22e7237fc00710ad1b863ab8b9a8dbf1d645cd46dd8e762e621d4c3a917451b56000886485b70b6c5b946d3800a22822dfc2dd0b7d03d607a8b948da320445cf46cf901a2e7a345c2c10d151b364c38ba28d8b260c5d1439b94060e6a051c0a11722028a15fc001057d1b0e4c28ba285ab0b5450b46c1857a052a1d3c3a717450eae1d58ba2875b0eb45d143b187622e8a218c2d508611afe166871a8d7b0aec04040f981f22e52078c0f1172903ce0798b9481ef03dc5ca4033857200ca0e5c1cb17351aee1668190838f071c5cd41b383662e620d6c1ad173101e60018078835306a45cc41af835e2e620d8c1b117311ae615e86d484ab09545ce425784ae2e72159c00705651ad639b8b988d5b1ce45cc46ab8e662e62354c2dd16fd1a9e58d8ba48d4300245c1469396262e92344c813173d1a1e58e8ba48d0b2c645d24683962a2e9208bc117172d045608a8b968aaf155c5d246818d822e5a33fc2bb0c9d19f63628b968cf71aec5cb46458d7a2e5a302c815173d128e35f8b96893f203c5cf433f90162e7a19ac0090b950be624f84a3175d011602286051731031e19f80c71aba357c6aa8d531a5a2e540958d3d1a8634c417c8d17019a3462063c3351a7a19145ca8d2d1a620be468b80c71a3119e67a0853d1e850c764068b9e835706ac5cc4317862e0c741574677974a2d643cc85c8873b0ba41ce467581a2033c1574673880627941f2466391160e7232ecb9b02d2074c0e7465b9bae1d9c6ec4655887e0aba08dc11b172d17e615c88a90c3a17e2183cb9b0ebe0c1a326cb9b06f617443b182b68c972b74324caab18aa2a8a307c60f19810cd619a8d4688bb117480a464788ba404a322c3351a9117d62fa8cec8be3))) (q (ReplayFast.packedGroup 6 0x296614680f0949722f4522c9fd13bd164e04980950b25290e5ca80f3179603da114c08d04c608a24c3c57b130d28fe5cf849f0d121a442154a3b86ca3b947638ed0931318f47e189890eca0b5c2fd8a0f885e191c2628a0e94731c04620862e86ef20f43cb83769453228c45482b0944f1e545cf4a2587d6226418a885c942f229c5544a1595722ab2501c09317291ca650589fd07c1002e4b68729142a370c5098a0300152856197800a942725f46d74a119f2e28c47cc491b860a2e5224bc49712362e8a486cb951219283e817833894070bdc06349fb8cb636c24fccb99006e13944fac15f03551fde0e987f693e72d645158b1e93df35540958d528487090c53d49e987f20fb211fc24b047e267246ac8d517350e8e15885330df60e8a43bc8771739279e02b864493c32d6c5b4855e8c8b00dc019417b82f6061432246818d0205e433d49d5974a2d6c34249d18a0a13624aacab912a927365608aae9393222c53f4273959a09cc53e42e785960b9a47ccae50c3e244a375c2b10dd623e2173c2e7057d271e44382b08487090c53949c58ac6158203dc1c500f61f0a4e1c0af056927065cd875f0de20c2a2f5c3930bd5241648288ee937b2d5c4b749bb8ce21f6a4dcc5890ac1026e5cc875f0dc60c0461386dc8107026c041499989b62eba004cb530011237e3af82b68387266c46f89a503860ada4c9c6711335263e7e18765114226267e88fd308ce3ee47de4987812625020f3cdd703ce37624c2ce290fda38aa4c1c65b1b8a0d3a294cb9d0726178c29443778cd618ba176cd2d05d90c161bb8045060926067688ee48eef375c3bb8dd892ff03d402480f092fb375c0ed8dd892e32e6415a87cb007a06ca448c927112125be1c08525073e220c33382b692db35e40b08d7691f30bac47c496b97361bcc53d82190dbd25a65cc86e30eee1ab24b3c9af0cce26824b2cfad1f791fc63f882b692c302342ce495595822b0c49b8b98921324245cd490797360b8c37e8906929f37fc703494597362e7437886df042e132a4a1cb9b173a1bc438382170dbd25060af8220927f15bc2b04895924e225249ec125172d24ee51b8932927338a43f88e2a83a307ac0e886c2926f057c23a420d8e060834317400995c2002249acac11549077629081dd0b2524ce43586d492630c6c18a82ae925724ac2728b98925f245c6268918925b185448b492b8c062b2c449421b841a086c25244e79582139a3b6cdd70eda376248dce8d05b23a3a48ac2cb055d24367b5840b1ed9125e746887b1d1d125624b8494921726940e1899a8daf1b5c35c49098dfa2b74171890782f61b7a479c7dd11e517ae15b85eb10e6241661388ec9207187c5cb4857973a1f7c42b41379aaa354c09b813d0569240635c82b091f30ac436c86b891e71f8c5d848f19e723d3a041c0830d79238e15d82ae91c3016c3fd42e985d20afa0bfc17f02da191246fc87f134a092c48e487590ea23761c089a091b70e4c15b887f123921d6619866910e9235e1fc83e283031aac0c086ac91ab2b7417148cf9f823f42463c4150c5923064458adb123922fe08882b491431c942fd842f0c8e0d1c2628360892b12545d7418782fa061c322489f808a114a44ec7e1056d226e5608add154d22661f38c0707c5225e7038e1c912322446268896912b180c44a48978c2e2b9448c48959582224e4748c4911d5224630b8ae5122d223e2ff86b490fb187c28e441f972e19c44d08241083e1a0243bc7e10cd21c0a438cb97141221c243ac381056e21fc4d24871972e19c430f867a90d3180c47481890b7517f62fe810090cf2e7437887df0e0d19f610d820f0e0d13b633e8c310945060e473818311dd0e0e5d183830702196427648658ae6155a198c4e50661218e336867e89fb13f426c4861973a1bf43388b630c5d19963328b9c90bf2074291485d8192032c157425790e2195a12ac25517ca095a42dc1010561216610382050f85215e37a870690ab2b84350485384d609b455347eb95662ab20d9cb99035a2f7c0d947bb87261fac3dd4851840607fc3e1484f97362bac171484983320aba422c5ff020120e621c8437055d20be01b8580904f054c0b886c08fab2e5406487d4904b054c0c986c0902b2b9455141e38382078c3404813856e0e4c440891c9023287450f82b08ccb19943f0880f899630fc3814803943a200a406ca85150e0ada29ccb9b0a720722404c30d019600e2401c86f0cad195621e86548b032e541468580854b0a741528bae900320d440d870a8ff700dc06581950065146e28d8ba48fef056c0d847f3974a15cc101855a8fdf20f45ce47e78aaa1f661038205055d1f5e5d2856f03fe155a3eacb95051a021c07847d3906a2064368429b85361b423e8c16f0d811f3e5cc84f502be1f360d48beb03551f2e0e981d705691f2604983a88f8f15b42b040398072067c01947c58d1a19fa205c40b13e62e8a3e1c31f06420aba3dfca2714520ac23ddc4210fce0e4a3dcca270f57221436a47a9974627942c947a7973e207434447a5973e1a6419f472d8e5a1a223cfcb9501f22f340794781811e03d23bdcfa91f750dce7ce8f7106e51de67a38f5a8ee73c7479b47719e3a3cc23b7cef71e191d9e7668ee08c173b3477346078c16181a391ce2f1c851c867178e488e3b197c70c471b9c06) (q (ReplayFast.packedGroup 6 0x17d23aace29050238aa39ac83d067d1cc639a87311c5238ac7108e1517f2384a3a9c9e512a6277a2f8c68d0d220baa19ac753066916362c6833486b316342f8433d867a0d62197c32f1bc9125e0638de6866b0cd43aa4371866a3eca1afc35f092e0dc476d4b8786be3b5a5b9c35f1da90dd67b28374852b0a545ca4b43828228dc30742e7862a0b9a52cc13f16e51f265d1857b0f911fde3fb8b9893cf030c4f34601972a17fc3008a59173124ce4518932927722bc49d4257943a095a42fc85f173d1f4e3e98b9e8f73258c3dc48278f1a194c3e248018326209a189c801173d00e61898038898328ac5d28a3109812b862bf8b42874705041d14a8980aa2e1a347c95f0d1d254625a8ae090072a245d141cf839e2e6a1bbc3771739002650380088f0f25444014329812a0ca2304c7270c111e063c08b948f0b1e1c3c24a3994722e72462c8c511860ac25dccb570d0d2ede5988684976b2d6c3424447888e11241574bb38f1e1a0a5d6cba5089a155a5d5c44d057d2ea67b1837493ab28c451585568f132e944a58b310f1227525d3c94b16b626825d0c94b17492e4e5158ba496e704cc4a4888916e51b863b186e097232cf43544b8f87460ac258bc44108860aba3c2c653162d0fb620a83ec874704d4097878507452e3638a88e6819b03345ca4b8b972e046c5e3811c97131d4c2f84b87818606543224b8586a61d5c297897d1b852de65bc863917452e0e5cb811b179213c25c0c06500d20892280cf4b09bb14047af84dc96ff2df419f425584aa2e72039c07100ee0892036c06d00e6089246fc76311bd2df63cb879505612dee10c82b696f33d041de8f4296db01b45b64b77907a2e5a5bac49f188e1b3a5b9c5bd10de1b523bccef118163bca1b9c77906e52dc65cf8b6f90761a222a0c8b30a812db6039822296d7187c48b4b698d321a5c2994b55972e281433d4b51945e2a8a1c8c88b07212d363818c3b0e090c8e56d8322951f2a3c5ca406f844201bc1134b47973a384c31d8b419c3a38ca59dc57b012608aa1a4cb951a5a0d220dac03d03ae06d22c2c2610b092cce2b98560905f2e541fc8b95019620ba593cb9b0ebe1bc436f4b21974a16240fd855896372e74340820d083d10962128b9c9633256c4af82b0962f257c337867e94232e7c158842b0d2e0cfa17cc12702520be41bc499989c22662319ce390c66384c70e44b989722e5a2dbcb570b6d0f5e1eb8b9e8a2f3f247e584ab0a2d1fe671487f91c5507ce1ca8a1083df07bc0f98bae8183030406182ae95c312cc15a8a9515c12c567a78fd11ec63f041ba8b13866a3ec22ccc0930b312c3634c869705612c2e5d182d107552c2604980950f51045e08a8bd3022d2bfe050899a95fb27b44f283ac95df2e7c34c8aee957f27f44cd464f8c9e2afa57dc79916b62c7a1d5cba307622f341d54af981b60ad2577caef173d2bde41e862e95eb29f461e8a7695e7014408c4095812a2e523d2c7a5173d2bbe40e86ce95db1e3c5988b1e95c71e645ac8b1e95c3000c15b43d581420f5256fc8890da907364fe851c83972e6c0e58bc703992b5e0a98ad5851a0882567c15708dd2b2e56e89cd91622732562cac1155d2afe14a8220956f2e7c15582a314d60cfa49ecaeb0649169e4fe85a690c7218c5cf469b8d3624f441047a590761e9255aca1b14232d5c58f493d8d2a24f45ca486390761e9a410cb95103a20845cc803d01e5019e17d80670229092e77d8630830723bc0c1824b056d1a3e347886289fb2d6434941ed89b613f20d6cdd71bb207b40fa82b4835706ac05381ac8157088405582248947187c25149c7824e04a45d7498f81ba0ad2264cba50ada13224b6c07300da087a214cba516b210a23f9cba512da1fcc226496d974a15cc2af434985da0d244f78d3c92371a4430d8844921b2e6c57583a5138e0fea31ec57307510f5e34a83d68c1f0b6451486d486df18f44c7430592da370c5ca83051a5a0dbc5cd852f13f6183a17bc96d1b8a2e6c5cc8db112fa0bdc6e68de0914318f44504753921a1d4a1b9ca11121a0dca26ec90d09b91c9e4b687268c0f125c3034359892e0d6238cc96d12361c64724435f892e0d7a39cc4970e710cbe4b6832e956325b417b433b923625b419d40c792da031a17ac96d092e246c17a471d92da246c38e471792da246c38b4333923625b424b83331e192aae48d896d06dd21ee48d896d0e32390a3abc96d1236183a1a9c96d12360d4a1a4c96d12360d22176c96d12360bb232fc96d1236197c70f472f80161cba392c63d0e490b5e31e82d68beb18f42fa45fb8c7a17ea3aaca110ead17c6508875486eb24341ba458d921a3da42f8450194223e8219aca111f450b6643d82d917450a9e2c6850108320a9c2d9833481f32e54092803d01f105ce0b986c095432e7c2b8884105621a3419f404b8356012c0d8462b8c562e7a54dcb9507fa25fa3fec52d1c6d1fe63fe87f9056d2a6626b8fd8951f03dc5e180f49267221c4994a898d8a31243614a83972e031408d4a81817a0ad20e7c1c717da073a3e7cb9900860a343e74a718c3e2bac4894a6f9c520a14715430986120c3c1574a6d974a1e645ad869294d71e645ce4a698cd2267a530cb9d16b21bf43834a5d97460fe41d7480b973e1e645cf883d1015296e48d896d06a614bc307865b1b89) (ReplayFast.packedGroup 6 0x326266fca0b0b15337642186a08067017c0194cdb82c21b7266ccb9f0f1e1b3a66bc1570d812b164538ac499ab1e74669c6f70d7133465058a010c5919361838b9b056e184c3264ccf87020e7a666c8830a4929a64d78a68999707f43674cc9952a1b4a5e0c88b1781331e4a388748f5721bc3d54bbb8eb22c4c5dd4cc58bea283a661c77b1739330655c88a7155d30364a58c0c941b28343504bbb9f823eb47e88fbd1776283a0b9c145028e32ea0a9c15302e532fe43787b8997b38a464a8e2a9977203453e851111021bd415b4cad82a61b02432cb63064505e60bc81850e11091e5d2886483a3091c0e882b6995732b415b4a939296222449d49c58b062712546ca8d15262ec264cccab056130ae48c8c2b1239324e54a82b68ef7222c504867116c62f42323cfb91f7a1dea262c6470989158e5d285630b061572638c88508b50dbe64c836e970b324c6388b8485e73c1c64c82f2931332644c4430598e2324c1824a5b992631c452d48a1993222823b7cf070edd1c666388c930e311d06783874089d73c1c275433b98e20cea38ecc7119261c7238bcc7119261c5a555cc71155521ee6388c9310f51d5e6388c930ead0d4e638835285db31c4176452f992614ba32fcc9318e2197a397cc930e5d002e649800b1bf63842217cc99085d131664c84c499733c1c7884cb7992637e265acc931bed32ce7838f12996315fc2b7868289a72ae451088a709a532be3d087a30b462aba23cc15f0ade11e2656c881102630ac48c4cab8a661bec5394ca9872624ba653ca090c36244a2eac88b14f90e662ea83990841157e5d2855f17ee155a652cb6517a12f5e1f18bd707d5312e3798a87189522763ef889c97832d8c5e0403b8076034247cc15f0ade11ba199ca0911f10bd66498f0718e20bd43b787790665283e64c82d7141d328e2968e12994338d46ff871a993f2cb40498ba28c1b324c6388aab0a5e284c3ab45fd8c1a17f2390c7210679327651586769937037405882b4805f00bc026851498a321e46284c2982be30a23bcc7791db9326680b8b65203118ce7118632992f2e9451586a684eb1f9413a8b9c992b0a1414082b48fa305543e84c939bda07f46f747fd973a385471087fc8f372e942b6855683fb2e7c3cd81fd173932465d285b5099131ce097861d18e5305e5d28c170aa9323e02682b4991b0ff463b4c8b96263f02644c8b7117a0ac2643cac1155121260cd8848990b1c8c3034c8385a615b423b4c8182aa103263fc61d123131f6440891884e338a41388e2a844f15bc113422982be08a263dc43b0ade24da114c28d045131e61f48c0907cd09464418af504a2149263bc415018a0fa263acc71172e34fc4f783528dab0ac458c86d498e7168c497414b82ae052a1a4c34918e3345c0668d189827382470e8c1298df187c504891e98db281448f4c6396e63ba262fc56d087613245fb855e926f139449b4c5d87f203141f34c5b8b6a132262cc8af116a0ac262bc15f17cd305e60b855a8d8b1e2c3c682b08ba72e8c2e98c5d0d89314e0ae822298a32e8c4f28520989f10ac5cf4c4b94f2314453d4c41881e0fcc1f24861973a212c4304c3d974a111459043b7856a0b441db4c3b972a04943cf431d973e1e3c18e4bcf867a38cc72344978dfa29fa1a5c15508dd01c61d4807107610cf624b833c85e7125c3988e2305e638dc39c8e4b0e7e0d2c2758b730e863ba45c48eff0eb23c4c5e788a08c0f125c3034c39892e0d2a39bc4970e6d30de24b82f285eb125c17a4333892e0cca618ca2b15b62ab2459c65509c613621b7cfb906e23f041b787651f5a22847d385651fa103460688055006515a62b485be8f3f2e5401e879e8a8722cc2a1449382ea124a616cba512ba1a4a4a7ce370c6618ec4a74c298af6088251ecac3147a28c423746e19736185c3704c25870e162453a4c2396c619bc5e84c2197361bcc3b486de983f2e744a28c33128530665ce883b16fa0ac437b84ca982b375c3bf8dd890ff21fc4d585188ba32e6c30f88410ba1304e2968e3296f706045bd86ac90e321c44258b968ad715ac2df4c11917a18744894c0f94e6318c53a477b9f9a3f3c2b28fa70ef51b267e48fcb152e1b22606cb2d1569302e36e8c270d59301e40d88231761301630b87630e11300e00282b69803023407d4bfd87022efc334839e97f702b423b467b8cda19ea5dec61917792fe6132825f175d2e0e04e8b8297e7206441986888f272acc5688aae8f231e443c982b097e320ec5cf4bed8df61ae25f4c57f0ada1a9a24bce55052a394a063c497018e25446e640c7818e37924a8cdd71bb237145f88dc28d933f244a88fca8d8f16d446b44498d8e1b2415b417383ee11240b94be781260a341108be597e6087a58dc67116352f8e338868097c32e7c41d833e95fb27944f68afd017a0ea25edc8b114322b7455c8aae97b32e9443249e78336279a5eacb95080a010c077451f8a3e2e925e9c68d0d220ac20ecc1d903aa2eba5e8c99b18b6267205fc2b50b0a0244036c06d00e62e0405f4bcf9e4a3f4479c8fc11e9e2ea45894bcd9b6218245cc8de11bc625f46e1834e96bf2d7c3504bcb90d6034c36a4bc99736187c5de4bc792c60e825e2c4dd136b18e47a54451936a11425e0c6fd15ba29ca5dfc381056e220c4d24bbd9736212c1714bbb9f9a)))) (q (q (ReplayFast.packedGroup 6 0x1b7e5cd86fd120e1b7c3b482b690df287467341538332054a171c2b10c3a20ec17148118d321a5c586881110de2b7a6d4c783113a1f022eac57f165a155a1b0cb570ba90d1e1a38360981f1bf46074da78de629d2302cb9f0f0620ec3024da582f20ada5a3c4cb1866219a3b5cb471a0511266aa84491aa51da63b4876b1761368e6268a6898371964334868a890f091c60d84869447288c3d541a1834214526d0c2ed069d367e7748d9d9dfe32da6cdcf2d0ee1366654383fe9a7734ec7904d97818a0f8a6cac04307fa03c26c9c573012608926c6cec71b192f163b98bc4981f2d8c4458c0e9a3f37fc70386351a3d24ee442893a86673cec7a741f197362104199861f110a15340f88c5a9b2324bc0b688929b1f2c346bf42d58bd20b526c6c60b0c62345a590c4350ade2c826c5c6971afd21ee6ff8717190a328c43d485596c221526c4c573164130be61786cc9967222c6114bcb851612522fbc5f71bad22b615b83810d151cde45681411795173e517878b0b9d0d7e39b835e986f30dc1af47398e6e1ce2217cc370e710d462178350868f10bc1a3474199661d0269accb31e4d32de6598f24865f0cbc65b40c7818e32da61cce4d187132d66f18cb48e6b1cd45cf4cef9a6a2e7a62dccef173d1e464a58c5a8dd71e443754d439ac22e7a676cd43174918a63148b9e98e733b45cf46e795b61b9a0eec1dd17451eae4a487aa968704b46394b15827e2d0a307c13f0282183a414c433032e13944e844f3852a20a2102c443040910de2d584f285cf10dc173491b9152246a49dc9571275287e3ca8a1f0df61c3a2f6c5ed1629326e03b8c9a8e4700f409281d7009e01e2303c7230c0d361e25684af06f136162998d4c9b072e6c30e8d81907623526bfc9e514890a865cb89c705422eba6becc59154d2a0e5cb89c7150535ee5ce87970cde20ec2124af3972e04945794c21973620cc6104a9195220b6a6bcc57317cd35de37d8af69a53021c38841379aaa354c69481369aeb0fe444c49a39696268a546ca8d1f952bde5ce867115ed26ee5b186fb137535ce5d281fb1ab135c62b785569adf0b8415f4d6d86f20bea6b5c92f1182017c5058114861f0a54367403b861e00ea6b4c08b0b49359e37d8864813320f43404085813202124d1cbb113ee268a6b2c19503260aba43dc87b0c0d32361818c8c8077065401d4cf799ee3f226b1c8bb154528e65ce8b63107628e266ecb5d19b9358641d8783067d304e71987208bdb17b46094d5f9e5a3cd238cc42b18190cf638c833c9abb23b462a88e49ab7203453e4d598ade2c5c2ab4ca79116329a6abca01167935464938617123d294e7e584f714a629a26a7c21914e925062b78940919f1d644674d4d98b2339c1584d4b962e157a6a4cb1711f1351e297863486df3cd47a7836e8e471c7429687229a8b18642a64d4396521a1a5e1cb9d16c619c44258a398dfa28e20d7c1b1178606ba17bc2f719692f365e68cb499733bf465c4d4185561a225d9cba505d62eca69dced11a4117b62f68e329a730ff41a041319aaa04c46a945098a5e14246ec456788ee2f7c23844f389e6159c20082990b7d34de2218b1712621fea69ac7830e6934ce02184f507fa0c241a0473597a61cd2698c5330c9134be15881670a9934ae5988ba48bdb18ec70a45099b6214245cc44b59f923f2c27b84b5096617b2694c00508912a16542888114f908160c982049a4f0a8c08a4d25896611da67ecfc113121d947d68fa70aca33f23dacba916262622361c7b50f6e1b0a314c83d0c51348e1b88fc09a2b36c45cc8b9b1b8a25f468a424b9972092a690cee51a2d2dde69080c516ed3486066833e9a3f2c542968e329a3b033419f4961859a0ad2284c52f170a14246eb42f9972a126c17c89609a37392c61c4479886a167423c422782be089a68ccde1196931965538c65154517de2fb8dd89a2f3bec65c4d15869e14ba689c1ff04060aba14ec29d05653446022804311cd28564538a1499ef33d47e5436f97523d2c1b74bdd8ea23d3c5c48ba919ed228677f874319662e2479287591e722282111c22317ba0892687c52f1c1128f651e8aa686df13741b7471b8a5e1c6a686cac3154d327664e8ba49a173b4c7724d099df632e47904ca189862c7a58ace091941228658a88a09a0f0cf47048e471943384c5a38e1d1941140679a85009a0b2cb458f4d039c8e0cf2680c52f1c123872042c0850d7933fe2c2822a99fb3f442fd8a0e89a328c451584d08ad70a3c2b54cfb8ade057c27a8b1708dd33e627a88f899ef1d6458988cf919e228267ac4b3096a0ad250aca1915b62852602c38111b60adc1c98c4d10e61b4a4e0cb9b107627024b0ca43172a00f44b08a8e83bb21e459681dc818730145cd403980aa030c01c47d197a60ac430d81008dcf28ac56246d990f22ae437342a185420bea2e7c6d90dde1ae2102c2050fa10e662e7839899e71bd454b8a7499e33f2425a8fca88bf17fc22f8844959f15bc5674b3d93ca22c44ef4b37967a2cdc5d84cef97a633b2413c66d104d33b6420862b1886127a1b2c3651d8d33ae20085be99d328ac5ab8aec8dcf1b9c527476f8ece1dba673c86b15bd33965bd8a7c99c726bc4014117822e2e5a5d9cba516622eca670c3790231329e2d18ca698bf2e9462f42759c5209d47154c99825e) (q (ReplayFast.packedGroup 6 0x1e3c5988c6a80db161403682b4848b2b6c657423b96ae17220a5c1f70295078615785b9029504ee5d28799176902e62c2813b17f102ce122823b0aa500e601c8b9480b722345e8403f83c20ad201cc0b9116602cc5d2894b16ae1aec16782c9007e28c421f845708b217240fe88090aa61614029847f172e00e406083790a4e0aba01fc0b9016622cc16482cf174a252c5ab86bb08c2052c12d80b3116602e45d2894b16ae1aec164805b0b720b3c0a5885d055e021c12a803f0bce2a4a12dcb9700ba0a8c01c80c1055e027c08f812506f21614404825b0f320ed2293c09f023d11fe4a58a9288c307f42e0425d8a4a29dc539825d082d00fe5d2894b16ae1aec04382bb059e0b6434883950d0e17242bf880708562b7c4448527135e26ac23083fd0b0a000c01f88c9119615041c0446184460b7c54f8a9d19c909560598ba512962d5c39b857f0d5222cc0598ba512962d5c05c82c900b616e41678bff02960abc15d82d90d220e5433b85c9100e10ac56f82550b6e11fc49b847502c228245d28527135626bc4448b571296118212aca0907fa2d5c4a58bc7014209542c28003007e2324465854112dd1aa645980b901662e944a58b570d760b3c164805b0b72052c42e82af010e179c354473794561a1a354c94b1525179e2be8641153616122a0c7d5096d118654f8a9d0d5a2dec0c08a7f041625ba17fc9f10d5105a634a8a0102d1077e4d483810c06311a05cc0b9172905a62a087528173179c45980b3174a252c17f8b570d762e5c151805d0a1a16b42d980c5082a02e408c8af31ada05a42c2815d0e6e15d423081df138d1cde5d2894b101207f42e046bb974a1e3c5db41df83be1aea17fcac101662e944a58b57177e02cc5d287370f461e8416c8b2316060bfa5dfca2b0d0d2a4e48d8dc108550bfe5d2894b1a9a0bfc62c8691155e0c4c5668ad90bd11cde0598ba5129617022dbcba5129616da2f3c5e717290bfe5d2894b15820bfc2e08a9308551aa659486a88bcf179c0598ba5177e1e8439b4bbf974a252c2e045e78bce2e5c46345e7958202cc5d28bbf16ae0b645d287a10f4631644a58a2b1b0a1a1c5578ced0d220bfc5918acd15b20c4c2f34bbf81662e944a585c085132ebc5fc828904492e36056821e830b180c0c286b4916702cc5d28b9d0f32252c2e0478583c6087a3bac6970f090b6e0c086ad177e086410b8775082e0b6c5d8474b87060e04617435b833e371a059c3190b6a02ca141c1770e96071213fc81d0d11078e141827f056902ce2b7843b0dce14340598bff09b2067c45982030aad02ce0f18b97087637844f2856f0dce155c3eb820300ba0b642868415171a02cc1ad8c2718a92e3615788a71582067c5c680d09bc3078c5ca8b97118d3156286877d08a63154476480183fe20024c1c9831bbf284c68c4ddd90621a22408ca1f0d2e15044084c478a8a16ea380c7010e0a311c5ce435b86b6229449488ee9bb70abc0508dd584060202408c947143e20422a1c947172e03145e880a1022a0aac15185431739231e18c88c683c7078c5ca4bfd8ce22d8c4cd883d041a35dc6ed8bfc83c715bc21d8dd5063216d437382e50c5a157c2ab8387141610545ce81fd107a19c4106870317a235dc441888903c5376e30181870d02224c11b8bd283c72f4c34081e3056d01b6046806c9bab251c5a34dd38cda266a2a1c33f0a86277a078c29501e1124e2c484929ba3207436286ce8fdf07f40fd87ef067d2d067038b411a05260e3048d19130632d2178c83d05e1373e1ca8ade9adb2e5c05c8d6c9b9705742a980b108e902ee0ce81ff02e2335a05cc0b901760d6a5c1cb9702462e0a404c2611011372637786d691670b244598dc7833a0aba404c15d0aa5016e02d88088efb017420a892906b50b565cb85610aa6040c15082a905f603a4071822083132e746bb8734830b1df42a281850312105c16a4d8f8f1e20746df453b977e203429d4a37914e2ae450c8aae8e6f229c4a58d8f0266221451b87369b8328cc4994c6b8d0a31ac3414dbf8d9e30d43444dbd87fa0c243864c399c6630e26ddc8b51a6130fe5188aa294f329f461f8a789aef2e745b18d769b3f2dcc6cf4db980de0ad2407c80f173936de338870298eb2e546968c749b6b3bfc3a04db390f61c7431d8c8499d721e447c4a3d947a2a8a5decbbd1735109e515842696b3276c19f424397362e7437e89070c5e090c3834a618cd21c1247ac8a511ea23ba3b7cedd0c621dba213cb9d16b22e6c37e842714c2241c121c1c104852d8649c8a6f0bed2d561fe8bd694f70fcc20883e6909b27fc5b0884d0d4127d614689f4848729ec121867d056d240e4818b548aef207c34445098aee33aa1a8cb971a7a142219cc351067132ee4588aa6989b2684626899e968f1a546ab455583fa1e3c2aa487187262d1a3efc57f1662157a2e6cb9d10761e0c3ef417397362e5c30f88710b9a2f4a0b6cb6302e632ec1c9892f02da23b26d6c1fb166521f6504887c94e3222c5048a709a73010c69c4ce38cb2338a328c9af0ca2200a295c6950a5536ae7a5837487db03141f64d45973621046a244b9970e3ba20f4c1e9097130ce0fd844d1a511c46103871081f30a5407c4b478c2e24622b4c2990ad11f7e5ce86f10fbe2d1a171c2e317351da61c988db0c2e24ba265cc330995) (ReplayFast.packedGroup 6 0x18640f2853884030d8c6c24189800e062402d40078ade00e402d81fd087614342da81ed09b2155c3168ac309c22c1c3cc8b110f421e8c587840f08262e7462c82ff138a14ec5578289000e2b3456c80950126105c40141eb8f062e742d785870aa900e602d80390f1e07f421d85b50ade155a01cc05b0072062421d856f172e10545cb805d03fa16d41f68557054a29aa0c4c56f03fa10ec2da85570f421e8c0b4403980b600e42da843b03fa231c5cb8d8f0ade155a01cc189087616d4560862d0826103c50588c7172e06740cb819f00b607f401c856f127e155c1c38b070f322c443d087a3161e0bfc4b38b9d13721cdc5e98a3f05620c4c42385ff04021aac17482df10ba11fa0c4c43b0b6a2b043168413081e282c4638b97033a065c0cf805b03fa00e414a881d0ade24fc2ab8387160e1e6458887a10f462c3c4b38b9d1372202439b82b10bfe062442e82e91ade01b400184610a4e0b7c35a820b043229da0c4c5b500b610ec0fe856f0aae2c443d187a1033e067449f83870c5a282c39b82b10bfe2c3c5608039070a07ac4d489ad18b22abc449826b04b9016e02d8b94830b129c25689c683032fec2374085810a0aba060c2950309021668980c10109016e0c4818100b6207415f843b0b6a0cc40c48b970efe060402d862113ba274c40e8ac110d2105402e86890556045c05082dd13ae276c34b8aef0ade0b5440e89e1107e2f444d0824103be23d44bb897505650b565ce855f0fbe07ca15fc43b0b6a0cc428684d909c62b0c4f288b110d22e5c20a805d0d9e1a244ed89d70556045c0508ccf03930c044b481c885671b8c6d4425d95b2301a02dc5b503122e5c1f683f30a1a10ec15984d909c207b42b780c5082a01740c08947057e06044a385b503122e5c1f6850d056610ec26c84e311622b0c2b7803903f62e744f08d7f03f6251c4f28b97018a10544eb825d1a26034438a80e711d22e2c02d877c857f24fc2ab82d502c20afc5ce82e1128e1a5c34c82eb17da3612170c9fd16790afe5cb8119138a161c4e342b383122e5c2b784150b6a01740c0843b00720fb45608947054a0acc4eb86990d2e10ec5cb819f128e16d41f684030efe15bc0628b9d13c20974459835b1a260204050838b17a223d44ba82eb15f50ace4fe8b3c854b2e5c06282a3023207ec08b80e301d20e742b0425d973a275c2b78b97018a105402e8001057e0ba458682e113361bec050811517160aac07180e906f21c1c0ae825b8502087a0c4c8c903032e542da81890b6a06043738676830306045ce883d067d06265cb88c6830b2e5c02e8d4105f506060c0881d1b7d060634686910a6600e40c280cd0d2216d462081890ade1a34286843b09b2138c2708ac303da0cc40c088c70c5a226450584130a8236146e481fb0abe36fc4e282df0a762fe45ab829505120a944b780e30566180c34041898ade10ec2da894b06c6157c6bb41858b6a150c5cb856f030a06242da8b9704b61a44346839483131fbc4ea4185887616d45608b950072179c40e8543172e096c4a5856f0c5a104c2078a0b1036208c14a819d033e0cc40c08185087616d45ca80390a862e5c12d894b0c5a282c0ce819f019a1a443468b5703e607ac39b897517a616d45ca80cd1132100c1c28543172e30d421d8ac10072179c40e825b129615bc3168a0b052a2d5c2a08dc912de07ec40480030c0601b44728187014237540c44185867e1fbc405884716ae24fc5ce8b1f12ce26e4591873705be06142308dc904ba21741ad808701020e7611c822484bb0afc174839d04ba19b4105888f05610b7e2b7843b02c20b7c237825f0a7507ae1cf89a501420ba46ea835a831335bc1ad41818b6a0624374850d08762aec40e83310d562cfc32781eb0c9e06243108aef0d2e16f40c4881d0dd210ec55d83310d5a2cfc43c8a4f0432193c4f28621033e06044a38c0d0e9611a45ec41eb89b2138c43c89e50bfe22c44778811030209345bd86591b521f045ce81eb03f6174c3c8898a9023293c2de86970d9d193e0c4881d0bcf150c6df8b968313286455d85b503110a0e155828280b7028402d4189981a06222a1c8c7172911a60fd8d13173a000450f8b0c83130624234843b0a1a150c26c84e310f22794458890511fa2aba2a1cb97172a105402e856f087600e40cf85e705ca157c1f68b9d08062d9c40889fd0a8511a65ca8b97118d06262da8dbf181a2e542b7843b0a1a096c26c84690cee2e7433881890d1a25343f7864e8313096c0c48b9c9193251c5a346778ade10ec2af425b8ade10ec45985570abe000412d87ee8313143421d84d908d22e542b78a1f0cee31642ae8a5901660622459c43b033e16da20fca01083d22365ca828d1b2921be0fd8e12900f13ac3a1448d891a3ee23bfc3fd07d91d4e5ae8a0c8e6f00041d0885d1bb51a063bf86b4883f1a0420f46e58b0a0dac5fc46a993ce0aba17fc82305fd1a1e42e83e28cef07f439a8949115e21ba31fc831082d179e5d282e90b6d1726598838283bf26b40ef45b79a2635c20c8c58703210b6e5b18a688403259c292825d135a26a40ef820105b511fe44c847e8a832ff45ce453b938a2662293c8790a7511fe31f8879135a26ac0ef86e516f6293a230c381199a0ada22ccb9d16fa2bda22bc86b15bd096e6bb8bd280730c6401c4255974a))) (q (q (ReplayFast.packedGroup 6 0x11b2549c2950e152a36272854e8bcf2e541bc85e70569261e146898694ef2e640ad81d3035d29ae5d284230b81296e0cb89d094b3296c5c28b98949f35c45d24a3f8292051c4f78449172d24e6296893917390ed62b783b51749216e158861910b50cbe1978dd7018e2ac46d88daf17de37622c8cb9d16ce16420f8c1f1173d0a6624d829883bf077c5cc44bf897e2e520d6c83d035916be09785ae8e971d2c5d14a37929a362a3abc4151416222c1fd425d8eae0972068c35b01a119d63ab8674848b28ac12245b78b6e2e92507cd59174921c60a28870940704fc6e749f9928e355a36ccb3f0db116864fe85a0901704b44054403887628c456e8c86853f0a7c201408b8406022a355ca1d0d55088640e82208ad3363c5cf41ed928e07b2178c2f1172d02ee22580ba881310242b44487890e2e92328c651174527d66718ba28aef15dc5cf49e795d233724ebcd61173d27566c48ba4939b252467349c5929633a24e1cc5117451a0e5d286a718c21a0a4dfcb4d1739127e24f8b9e936f2c745d245278a4e2e62265cb9d09961c1a1cec2ab07390bfe56482fe829710fc0a549ab96ea2e7a470c31b11c126666df8b9e92af255c6e0499383f234a2413cb2117491ace4a688268837079c20d45c38b863d022b0c6b30ac1262e5dc8ba49307007400c803e8fd72b343f54977852a25fa4b7cadb198125a62bf8b2f193e2b5a4a7cadb146d012e23a804b03611ad63128ca0816f2fcc5cf407d94421ad2015c0b7005601f247ec9471afd1f363e68b988bcb07f42bf8b070aad0e1e1c385e4858f0b1c5d1433d867a2e9247acdd1173d23be5b1899286eb26d41ba48e9859a19e2036c06d174523766358ba48b7f2d5c4d24575974a344c123406d8ae607ec5d1809307520eb405580bd00d912662bd82cb0ae90a665ca849906f216fc14c8bca91971f0c36348c99086002245fc3190e6d22ce21d83308c8f3ee47d786471f7a3f4c66245a1941628242d08c78911f0b442b3478182be15ec5f28c288b873d0c5bc88be88cb2e5c30c86910b85012e02589c288c72e8c16987c88213042407d42c7858e0ea21d5c46502b6118c1d58071131d16fe3cf87810b3916b62d685be90f73f6426a8a9911ad12fe5d183f90112206c54783ad00ea2a0225ecfd9097e12f446b486982461e02422cae51951206e5d183f901120ea2376c6ed0dad204630e8ae507f5202e56d8ca68fef0b2c23847ef974615cc1d447e9928e2d1a3e0cadb16d2358a24fc49f18860cfa3d3cb99051a057c1748beb0351158e2b18aa68f230a0c0e3cbeb038d1e16518843b15b6285a3bfcb630cd22f423bec92f02a2224a39bc3f918ed15862b08bcc82772e944ae813b18ce29b238bcbab055d1c4604487108e2b27f45ab888b12ba242a2e5cadb0b951ba679d875117121d643928339098a17ec7e88fc116262ea4371cd5f1ea11ad655c8aa48d67346432d8bcc8a0728bc56e85028d5b26dc4df8bb08d5721b456f46a995d631ba340cadd145627321bec7a106f919de5cf878f0f4d19d612e8d028cbf29bc01f465781262e52327caff09e110764fe841c84430a545018220814f000c29e407f80fe029c0e743a194020e82310c2af059611ba0e5cb070b35025e5cd82b50f96025c0e5436786ce2fe21e6c6990d2e0e5415883cd0cad17b65ca81d30f960de42f3c08f151d0c5e18b86a88a4f065c29345d389ca0d2a2ddc089151d0a6e155829a873720fc1cd45af8df224022cfc28d0b0a01b40ac85528aeb057c2cf421984322e922b1cc69154915863938b9b1b8a37344c145559c0e1ff4711894e8a872bac607454193fa22ec44589128a772e64272815f0f96065c0d7452789ca1fda288c5a30fa114362ba878484bb0d243938dcd1a32382432f85ed04b914262fd8a0e89fb19d46b443ed87f20fb2271ca8d1f9113865048667134d027e5cb809f1a4d06be0d78b98895b021c02d447f883210440ec40d1855e1f0c068446985a21f2a230cb971a7e27bc55544578866167449b41e18caa0782201c7e90f750e7e763876e83cf100c5ca41ad8f060cfa045c08b0d7900fe6eb8dd9035a2e6432d8b9b03ce00fa1cec0a10d6604521c5cba50f3213f219ec7990d2506ae0d981ab191d0c4e5d2895d0b810b564538adb05a90c065d28b5718590ba64fa8b9885c32e6414689f885bf222c65242d59116282448942bf914e2b0c2728c3085672c045828510854b2e54049828d17a90a4e45b8b0c84d734b45ca8b971a7e27bc43d425d86921c9c6e68d19069e14bc68f8dff0e2e0cf46518720848307f419f423b841a2372003c319000d08662c483be83db22946bf41eb92360ac20c8c80900d9062627085ad0526142202dc15f15a9001e00386e7174900e65d283950475001e5ca805b03fa143401c8189172e017400387830f1e2e741518b97087616d4062841503da13642b1811909c206444e341e58b6a231a003c0070ade06245cb805d0072016c0fe843b0a1a16d4062841503da136427089e5116207942da843b0ade016c0fe87990aad07965ce8119128e049c09489fd13be1a640f285590ac6161c5d741e58f421e8c5878c4f18b2115a0c4c8c900b606243c18b9d087607ac3c6878b103a00e40fe850d0b6a0cc40f684d90c5a271456184e1081e2ebc62c82010d2217fc42285bb00be) (ReplayFast.packedGroup 6 0x205e0a08423140505760ae858516751f4678c87730fa116ee5ca885d0b751eae3c18819102d08f650e87ab047a24ca566cbeb12252afe45287688d1719643f089af0d1526964d28b94924f25f45cd476782ee05c40b78865173901664938d90808f011c02c811888c7345c65c87790ecd10165d1840508c50b1e5d182c71a25212e01a82ae866f2e7442586f7066d04fe09f812d026a2e7c5868b46933b080c68982c919f516b60678aff0d7915e6338899c89fb22ac18c839311810fde18f84fd0f850a3e2bc828f07ee16b2538c44f1959297e1ca8ba4947f2b0456d8aae930b22ac18c8a7091d32b345598aae8fdb22ac4ec83e884cf1fb41338b9c91a72e944a586ba910b252c2ab41c7838e0712356c4e50d591d4e57388470ea50b1e20282c686d30da41b3486f812603ee092803d01f520065ad8db68ebb048c60047559736370c32d8c2e8e7b155468d46ab915e1aaa270c9af09c1156e2ad8c1d077d1cee5ce84cb0c7f20fc31f46f191e630a442a46ad88762a6a34fcadd155d189e0bb86270a99170e47485c28d3b222c5758c108b571ab47a044a391162afa225c44b10010d461fc8686869f2e942ab8a310876234a182c73b0e7a1de4774427792620fb2108c4a3172d04de6d88305172e34f41768bcd04ee2e5409b8c43060a34f41768bcd04ee2e7c68a8211172e21040fe833e826f37fc0fd8e071c7e2e747098e1d1a0638cc4c28755026e34b452c421184220c1469e82ed1b622f3413b8d1517322e7c5ca8d2d06a20d3c6e18b851aaa2e5c420868d0d3a1a444708d1300022e7c0fe85ab0d1108461828d3d05da36c45e682771a2a2e645cf8b951a5a2e145cb89d7114e2b9430f8d55147e21040fe868d0d3a1a4434f83fb16d60e4c2f186f10fb61d741088a5f110a2402430c6f708b114be71b886f1c410c164308d3f05da2f342978b951a7e09dc4f783048a5f36c44308d3f05da2f3413b8b9912fa31d42974c51882a031462846a991161aa2430c349179a09dc68a81fd03f6218262ac68d0a652f265758bc88f770d241a745ab83f61ec460c45378b5616c45d7429f924a248c14f85370f75314649883e0989f229c3b44c47914e236a08bc05d082a045a450cb730e7e3ba427588a0988b35dc58c41db83b61d72621c1fb173931063e1862c985f373468c4c2d87fa1a1a148ce3f1a3509de0fd8e3f1a0d094e148825304ee2ec2614c83f11e5309e498873683c32e8c0f087c8983f0084011801d0ada2a722ccc0950b31306e515864a981f2d5c4a58b1e884f2e745cd883b084d1b465cf883d0da12ffe4fe888513352ff67108e3697f73b743188d2097e71bf45ce48179062205a5f7c7990d4d125e56e849697db2b6c45d8aac872f18541cb46938d262e922fec8b50bf92fae0be891c883f2e5c41e8671083d227615b889d0cd21f6a5eacb9d107a19c41064bcb92be374a412c16f10490b0e1618d6e858f2e8c0498573058d2efe5d287a106011c8638e852d0e4113b62768b96941b2d744238ad914191ab63568f4297732b746254bb795b6358a5dacb2516921a12519cadd1545183e51988870c1d015e5608056975715fc2b68682974f2e743cc8af696ff0e543494b7b858a35ba2aecb6516b615724c5c94b149d240e5d28a2b13151f9e2e88da489ff2e5c4208695120509e65b28b570fce2e920f1c1e316f6078c13c84fe96f713fc13d82b496eb15b467a8275081a056c15a427585a23492138c27504e11e7e51581fb03fa0c020d5cb951732006400e803d03561e7a502ca0b140a31e25b3c54f151200842f3441d916e10725a6c157002e344c2b7806e968f20ec5bf41c18e0e07043174b3f972e1a5450281ba967b2d945ab8c16892b10d424a8474964726645cb42718c761fe45ce800304e20ad23b1cb9b0c261d8c1bd4b21952e369a58ec89d0702306c15b4b07945a273202bc8b10ac5015602f805700aa07345cd49a7815e323a332c669135e269a294c66510ae14a46554b0596c6222c53a427f973e20f413f43a18ce22d8c1d048c3945a230c556427f8f0609fa36acd87138d11ce15888850da910e60aa843908e519e633c80030b852c0e43b839291072e745cd84250cd22d8c37e8c1f120e0adc406888314fd2c061ca830095ab2b942de8cc0956f0fe42f34a898a9e223a525c06f08ad142e1908a8889ff13fc2858bae87df10441f78c78872f249c1cb492d81b624da32ec92712590e9e5cd81950546015432e411185a204441d34219974a15b421a8218934b031452148fd9456234e56d8aa2917b28ac56d8aa28aa307f42a8469396ae262c62286928fa3366c7a645f98bf22e7a2a8c5510d25147630e851c8c2316d418c83ec8c030aac24f45f9917a257434c8a4b172a23f44698b97174615ec0498ad513da222c4fe8b5714ba2bf40498133025a04bc0628601020217e43e8861117362adc4d248d3911604cc096812f12361f445cc88d3008a0afc35487a717352696062864f06f20b3429e89a483c30b2c0f04ae983fa1e3c4c34ad5917a1a6402f895d1496222c4fe810111a62b6c48f4ac98cd226bc5ad894b1b462e9a511c8b914452a7e4a58a211a092a7621a888f856a167444740df81ae037c1d445239076148a28fcb6516c6147c5ce4a9b85b233aa54cc00717310e965cd861f15d60e92236c0bd01ba)) (q (ReplayFast.packedGroup 6 0x1cc43fe879086771bbc19d4a379e0232da51acf011a691d067808740940b3bfc69a4305970e0c124e6cb871dd526be5b9830492eb2dcc775496f9c6a340a197c32f1c1524d61978e0c80170cbc00540c7818e382a496c0c71c191c9e063800a8c6b296431a460994b238221a4c3490c111c861a4872685db0bb4304433198120cc212ec25d0e4116ee00a85ba92572dfc5d24579941615e23cbcb01174904460888ba285c71e5c3ca82e288e73224239485b97a6216a2d7c1410b5d24664528a3687ff28d41ff414f833a053a313c19914e105c60b88626915f256c5ff4117822e2e5a438ca2b15c521a64348b94904b28644b74817828621c21c5c38b174916962d28b9e8f8b04cc40b468b8cd21a2a2adc55b174919ae33587970f8907de0fb8824901728045e54551946215423f3c00f16991ca60668a928dc322bc58346b9825e202a0ddc1bb0fcd18365008b1913bd034e45289e501a614aa2b0ce3f06921c9c0638b971a7e1a944f785610d721ca461b87831a361b843068a5910c636c2476c78d0f163162474c8a51489231656085628e531ae4394460d9b8a2e6c5cb8d3f13de183239ec7310e791ca661b87291a3521ae45388148f23346c61b473d8e7a30da394ce0d0ff91bc65ce8e150a5a1cca377c2ed0e4d1b867068e090c651b762228a5a8d9b2e7470a852d17f91b2e5ce8e130c762ff235cc00b1c1a1cc21c5ca2b07151a965cb8d3f13de0cea351c32f1bfe002c70587308b47202c2d18adb0a662a8a2dfc88b0b7d193e173885c8c6f15fc2b789b6874b2e6c42083a48bdb3b74772824a8ba735543658d528b5b02845b28c4c8b4b207466c41a19736179c2f682a31876013c0d0454598162e62283cb95081603d224ecb97082a1bc21ffc6f912790f362108bb115a624720b2c16517290cc642c89b8864b2e6c15581770f210ace102893084471be428342178d2e2c344628ade83e707ec404416582ca1b9a0dcc18d133d05960dc82170b6a0c9410b8b9909ca10ec2da816503e60acc5058a09172e31745d182930a8a15bc4e28223125a23e2192c95d12c6252c2118bd31746059c56d8b9718ba1d5a159c1b911162d5c4cd818d0b46222c5ab899b031a085c21d8b9903e62b6c0dc85b502ca28ac2a2856f05660c9418c8330864b06343518913172e059c28582b100022c542e982ae85672e6c34f82b31732139421d88f9162a2f4c5cb81e48567244c0b382b10c6d0a4e0cc8c4084472e64146815f09ca10ec170804b169a31020f9c217037210ec0b28b570d2a1a5c34c89fd161a0a4c1e68b97072a000416c81f303fa1e3c4c3886b174507ce11181f3149a0c942728adb05b2222c2bf8a4d06962e1418b82b2864b174c5cd850b055d0ace37981c283730af410b843b0b6a059406687c303720c944658ba308e20acc505862c8567085c15e81650f8606e4066832511962e8c51a87a1181e0acc4a58b57114e222c1ff447186622a62192c1b9057a085c0b287c30f4204d4097888b0b6a2d5c34a895d13fa27745cb81f305660c941ffcadb03872b340e143258f8610ec13b833115322e8a159c7a10dde28d421d85b51b921ae45cc821509ca296c15941b996ae28d43d08223057a085c0b287c3028204d421d85b5019a2e6c5b68aeb0b5e1be45cb8161064a272424e8a47042a11d423884e505b22e6424086e103721b1c13b87290e2a2afa0dcc88b1746252c17f838107fe267c5058a0713ee19cc29a81b90d99030e5cd8aeb01860c1c15b44a1812615cc250454594362b6c4538aaf157114e617d8a0b0c9d12860ff8ad687a7110c56742238afe2fa46078ba2842f28ac56d8648842707945cb4165914e23a43488b9702ce14e42508ba30d4a25d449a830d0d4a14e44748691172e231c44584a1174610ec0b38165129600540068b57019a021c6898dd50b4a16b40508b9d0836281c4fb8c4d14d226b42a28b9d0f3205945ab80fd07a61bd440287050426085c13386dd0ade088a2a2c39307022464476892b15a60b6443c8a9b173215bc17f8c0708de151466d4935802a00345158935173215bc6898bea92eb18b456d875691f70c341c248e985760e5429c84a11746252c3528015001a2d5c0668aed010e344c6ea856f00b602845cc89cd08560ac40f98dc90cc60334505841b0c4631344d7897517991bc65cb805d013d14e62508ba312962d5c06684a301423752250c0890d4a2d5c06688a7117a128435286f1141627f462e44a1972e1a4434a88d71aea0fe44c284d7098e28145cd8adb11161b9c16a86a317a2101c5cc805f178e12842158d77040e020c29c856d02221f2a378c0cd0de202846ea46f18e222e743cc88a714561a945ab80cd0de22d5c4ae84a28de3235c6ba83911182059c47d8a3f094223a44918aaf17321bec55e856d18021bc43824c01802a003468984ac97d7271425646a58b6a229c45e46a38d4a1a8c4894b6d986a0e945e94469973205540c9834b08d206ba310cb990ada29dc0ca8b170c4129e605885528b8f2db42e38b8a84eb15b460f827514f12f361c98904970b2b6c5c24bc9843e0a043834b8594fe29cc24e847696d72bfc02549b58ee626d25a3cb9b15d60b8a57fc0db08dd28760fd893e940712a436a42558b6a0952499cbc9173502665cb8bd30131058e1b18524829f053c0b1844f0d81) (ReplayFast.packedGroup 6 0x1026274840891db266447685628eef1ddc60a899c940b281455f8a34979b04bc0998cee956f008400f8019172a031455b4bcb8c9631cc2b88c5495bf28cc5b489d6959f20ec2f987b10d112a6e5728c6493830e4c63e82b68f7728b462d45ed9dba12e44e042a586921eec687876b172e0a942f64a97905e2452125ced31dca092a53ec8191bb928ee1028a96836738ac1338e2881b303640d94a3797460e0432949c19b3a18c2152ced1054a3b1a4d9cddf06912676601803e92bf3cb479a460b9d8e36343058a3491670fd41ce80fc8e3b1c7471f8c84914324b429782908f370ff43cd486387fa2a5c6cb48579a1e18245558db110c637123dcc7b9172d19ce4558672864b02841924283973a1e0c33487e10505211e5b1866f12bd1bfe40c88310fba1bfa41ac2a5073d194e329894d1005201658681ec8f9b2bbc47a479b952e1a1a35bc85910511abe0e082b68cc3351c5e34341914e0d02231c4631e41123e3888c26891337344f143f5973a2d8c42b435d83fa1e3c3cd420b8416353a1a0c8bd17490c8e3c78ba4841f38543e68b9c8263222c56d8a7d041e0c8a078cfa71e5a3c5c39083491046346c51f89af09d61d0c5c48e151f720d0407884b51c3a04c43044341904628fc68d88a0813f081404f82ae86071f84330880e83030c642da88b280832e8c2b684f505a60fd40e78805060606041ae898f00820d020e9c0dd0acd071e2478489038d029656d8d3080ff01fc0e980a5081919e625a8cf7159a282c03344519e323672203cd1714690ebe42388350d6e1abc2038451075e0ada282c6e919e219e20e2c505038917265d1894b0b9121d642e8d748567127415944fb974a15b46a543af936613ea03ac075075d2016169856d00e112ce25c8a3687af3b441eb4271933a293a078cfb91e2e3e9c7968c631b3a3ce47a780f11752345c5898ee5119e3b447e48fcb179e12cc54a8270838b123c0e24385952e0e123e6cd0f17951a066878d4687770eec01f46579216356a28ace07148d12463598200805f15b428a802f03a62a720bac1750a26071a03dc4c700f5122e0cb88fc87af273456743c79c7e2f1a1b7c71b15350d2e56d8b50863b110c1a541cf97460b4c2b683b0814b02940e742e1891612440e34215962e11da108c8a30421067e0cf8b97018a2e520cfc02d006206a45cc819f17321f342728ac3114e158a0cfcb9b09ca2b9402440318062013408c404995860f1a016c02d00920462088cb99055e212417040f197463c5c31c8f2106dd00960cd8b99033e2e6c15c80f1004903de2da8c5e81e32e7c40e8acb100a2da43c686ce80530c745cf402583362e640cf8b9b173e0ae44e080250052067c5cd8215172a195c07b83d707f203c207bc2150cae00940148b9501ee085432b86810ada07ec56f8875172e2e541bc8a3b12ba27f42df83f9022128ee648821481ef0fe407b49c19af6201243ac9c109aa21d24e0c94713ca1a045cf816511d121d610a819b1732067c5cf89471736229457589fd1116354462f8875173920162998aca842b2e7c0cd819f042a1a022a2c56f032108565d1894713ca10ec5cd8b99114a2bac47489fd111605946a885b510ea2e742a2875f060e1bcc40282148a8b27f45d189470702162c1f8421587e2151410a8c2490eb27045b18874946f367451d8a36968314b45a04bcb9c3a2f1e2968bce8fa337fc538468183362e640cf8b9b0d022e923dacfa70fa21dcc26e8f511f5a1ed2180ca3106010f5608c83d502392e9e5cf869518e518f6049863c8b9317245d14b8d9732139453b454195b615025c3c1d700a601e25c2c6cb1bfe15524baced112e92dfe2b6855e890f2e94689848696e72bdc5d381fd19212d76146815f09ca2b660cb81b491df2b645ae86a08a0f025428340f981f21a2245cc7c310511f263e48ba290db2e6440e809a8f8b2824477460f8f8a10ec436860f0dce2e6427288f890db04cc0a084228f8b21b445c87c496ab3b4c30549b589ca23e242fcb9f0f1e217a3e8c9b50fa11ee641e8be2816302c45c6470595d631fa108c86d0f7106ee5cb861f03760842192c703137e0c943824b4d861a2d5258ace3f1a352c1e6da8abf0e812c0606488d68eab0d243aa8db095db196c6d0871a95bf09846294ad78c6e12b2522cdc314892b3e6ce8a37157f1de47724aa3972e10545794a9b98262602326cb9b10821932380c2ab06150a0e38182830e0116065ca83f90b0129d60fe82ab067d254653a8b2119250d261a48d19196a25443dd41c7838e2e6a54bc30906062a5c35c8993172d2a663c18862952f0c341848adb057622ac2998aa2952727f40e1481b97460b4c2b6881a863b059418e4a719a8e2f3c4b7852d14b519e679c875117121b8c79a86e917523f247e58371152e137433c8f4a8f930fe43e449e39a32284c176437186e233f2372c4230d251a9e4f189de8987189426186a686db15ec5f3436786ce0db42c2436786ce1b92411c92d0ff90a7e411829e92bf257c2514a6993fa2afa35fc2670d7d296e709871a8c5f2e7441d862e94b32bac445891e949b2e7c0b28799067d263e6418181131d291e70e8c3885db0bb468c8cb512a23682522c6ef1b9a32d43aa89279b62368239ec6091a1e36c432d89271b5d1cbe397873c8f231c9c49687310d961e4251fc727125a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c4538ac1118a172c5a641c9973a2d8c4594175914e2b6c560805911160b6c3708b6307260e0409e416b8bfe2e3a09ec99f0efa19bc5c7407b84d21e2c3c68c590f1e40140ba8283039201ec5d181d3173206046d8813d1b8a1eec519413d9e322094470827f1d8e2e8c71f8ab10e4e08142478d3d05da24b4398842f0ffa346c4d784eb1c2a05ac7dc8f2d03023f644be83f91eae368410783d71da208b4790813d1b1909a6412807b174607240e98b9911c209fc6d88283040a123c69e817502d63cb40c0897d1eae3e9c71f8bcb1b8a3ee44cc8269200a28ac56d864884d334b440f881915620bb449687fd1a363b1c78c8da1041e0f5c3938731085e26bc2758f390ea22e247688e15141a3f644538563156622847a78ba916260dc47e084dd0eca3d2c2848f351fa23c842718d8d0ba6181a116cfa70a0904f61468d2d174615b43038d551aa618f40fd809302be08ac09e85e082eb2e8c03d81c903a62e640c08bcd107a127c34680a482d72094102818111c210dc2b683f9086a144c1738b7f0c9e1f6443a82af0f1e05942d8808305de2f2c0ba888f0b3a2a240b5826f04d2124c277822d175e0b84207835507d10a0e0e48b9d0f0620f4338880f0f061ec44cc427f8082206c58b4275851a057c6898b3a83a72074560827f173a15a407b88ec839301ec5d18b97018a229c39b81e503920acc4628b98839320945d1807b172e229c20a806b03ca231403f8c8d1d8e38fc69f8b9d0f062fac5cc897d13de34b442b876b1da21bbc49686cb1a363c641eb863b0e4e384c399842f135e13ac6d887371eae158c5618fb912fa3f644f78fa706862b6c47e87230c92401467b8a310dd22dd47908b051b1a1bf44ce41c583a62c2a04dcb9d16c61e0c7098e3f1b6637142f9883b0f621a2203fc1e500fe2b0c2b1407f9732307c21a856d07f2152c234837900fd01ae5cb80c51746048c0478b8b00d6297203fc5bb184d01ee5d188a715b6026c03d828b00fe2e64102888b15b6229c615892514120e5c16a81c50f1e05945ab8a2b1332127c098881f075d07165d188a715b60a2c03f8b9901ee2d442d182bb038901ee5cb8ba300f61c4403f8b99040a07165d183f9152e18f203fcadb0dce03dc389407b972e03140e28b9d11162b6c4538825174615b403d88fd14561b9c15f848b08761b1c13a8b8d180501ee5d18b97018a071455b8d2d1a7e1bbc35289b3104a1f2c4be8b9d0f0627bc04d8fb915b60fe478c900500f618c476e8b9d0c761bbc3938e130e6624b43658ec70e721cfc2758b631eae3e9c2da8fd90c9238fc42b8d1b0ed628d47688bfb1e421ba47e586c914aa1f84530407b97ae01ec51884cf0c9101ee8028825172e03140e287cb12fa2e7431d8d3f0dde1c9c70987330f06026c7dc888b15b618c44538ba30ada0fe478c8f571f4e2fa41a78bd7072223045668f2d00be24a41fa8723055620ec33c85c31b8a14bc7ec887b097a01ec03f84be838b2e745b1878311162b6c4538ba307f22e6440e8ac10e261684363839111822b3426b84c700be0fd414182ab0392204a08fcb97023e2e2c02f875681372e8c04d88a715b60a2c0e28b99086a15b41d385b511fa27521d3c4350abe26e435b88fc851728241cb8b9d0f062d8c23b41c595b61b9c562871314ce298c07b8b728137209421a888b15b6229c5d1856d07f22e5c062809b086e071410285890e22232c324804909822d9c2d8872301ca24a455f8046838b20945cb809b0f963b1c5d1897d1a5a1c8439386a5136624b439880c513de34fc56d8631114e3b741fc8f191eae3e9c5ce8e130d961e0c39c873f09d607142da8e3f10ae1dac68d85ed1da22fec7908f3b0dc61d441ac8e3f1fb21e0c60f89ef086a15b4389804911fa36c42a58b67200a0de43da8821106a068434441c5973a2d8c3c1809b018a209421a8adb114e2e8c2b683f918ba2fa43ab88c100be178c49483f50be61c8c1558b67038e0afc28d41a19076371204dc43515b6229c5d183f917321b9c56085cb158a1c4c28d852906ba2f5c62e8be914c62f9c26b8b9d01361d5c155805f038903965cb8711040a307c21a856d074e179c0d08adb0e4630ec024804701ca0a2c24a43a782b60e9c24d87f7055d300e27283f9156e0de423485bb0f85026e5cc881d114e026c41d889115ca21dc623431d863a0c223e5c8a7174615b427a881b05a60c746de8d331252230219dc33b1a31178616885848587207447640df857608142f082ae81b303244708ba307f208142b68b1710ba24c416182cb01be01c41d487cb01b1030606080f297ff25f46878e3f0ed52fae6d883489143206440f85aa8a5f3b1c76e8dcd1a3224b4450852f06be28d463189af1e7236d45ee4be9941627f462e48db8cba236a3e3c8590f8d2c0e50483fa95e322ac4528bd68d432bc435043f5973a2d8c1fa8b0297cf2e745b183f510ee13f2178c05f05e12f8e34a883d067d20d66968db31069263e5cb89ef1a7e38fc6d942178d322c6410b42f1972e1a5417841cf931e073a004c83f0011291e5ce8e130c76291a0bac05302ea0aac24f4b7f974a0b9c3ec821892bf3e9c8028f231e763d3c5d48b1313123eb426e895f1e9514a65d28b7e88ef20f4294418585a2061423b4abf9416116a378c00b0de128d67638edd0c62367a4cecdc51b65) (q (ReplayFast.packedGroup 6 0x33ba09cce151c3a2f3c76889cd160e08b478b83d71e720d345ee8cf70a2e00f409c8b86845b2c0427d41df8f1620f43f089ba83a7282416f4185840a0ff41c2879b144a032422085df068a06120d0c03b00f62b6c50486b901ca271445384910cba173c623866705be07ec60b4185840a28ec69982c9185905d62248d3d05da34b4304413d80f604f4003811f007505ae56d8a16827b01ec01d80e514121ae44e282d51582124430a81fb0ade1e142e78381110a162c2ac411f95820b0a07ec6b30d722b6c69840f180f6271441380e481d3011428840e5807601ec3bd8b9c80ff207c55e8b90809f281c42188ee807701fc5cb82a3018a00ec551805d082a0bec24e804f0566238469b8c77013e038c0748b7b06f2056c04e404f914e013a04ec1fb0ade33fa02cc8c51a1a06a2027c03b00f62e6400388c4807720945cb807f00f603c402c85b500763b1c69f86ef114e23146d882ed125a3f641a585b11c7e081421b897d15b618c476e89c5200a0a8c06289ef0c723d5c7d38d2d0c121584319873f1a36318c6da882713263ee479687431712013c2b7815f03f60a3421b80c507f2024c4178b3b187603d458b82af04ca161407287f6809f3c5c51a8f391e9e2ea458983711f8213743b28f4b0a123cd47e88f211f9212ac5fd86d51da2047c33a809d1b8a013c51940e5894e271a027c88b15b62e5c7e48fcb095633dc52884b1138e1c8c027853912522d0c1b1409b972e20942b688a7183e08642a58b6706f207f4391882101ca1a24494874f125d00ee453834b040a2b6c1fe8a3b09ea00ec38688c11252236469c8d7d0592238a02cc07f00f6271402c843b0ade157a02ccd2d172e01fc078807b138a03f402c8ac30f4e00dc4c98d7280b334fc37786a513c62e5c4f780fd1b6218247ec892d104a01fc078820510c63b1c71f8adb0c62229c76e807b138a401439386391eae3e9c02c8aad146214a478b852d03f6209c1f8898b1f722d94796809a81fb01fc03d89c515821e140fd8a4e81e32e645608785114e172c03d89c500fe07ec527409b81e2294c179407f80fe3ee47098d3f0dde1c9c5ce863b0e66074c763816b1b620bb449686cb0e722e5c07e809b1c7e346c4d789ef12fa08b43b58ed1139a2c1c41281811fb201ec4e290050c723d5c7d38d2d027a36343058745171206844128fa71eae384c69f86ef0e4e2e7431d873303a63b1c0b58db105da24b43658739172e03f404d8e3f1a3626bc4f7897d045a1dac76889cd160e01ec31c8d2d027a182c3a28b8900fe3ee40ba85b103023f6420a8437138a40140628ab7030a1d642848fd11f822c4c5d48f4f1e5a3ce20d0cf171e423cec7a78ba906e213747a58f2d1e6906165cb805d1f923f2c2558cf7096209bc150407f904a3e9c7ab8e131a7e1bbc3938b9d0c761ccc0e98ec702d636c4176892d0d961ce45cb80fd013638fc68d89af13de25f4116876b1da22734583807b0c721e0c4e282690e8a2e240c08fd9200a34b409e8d8d030a229c55b807e830b3c5c7908f3b1e9e2ea458989891f5a13747a58f2d1e6905d64128fa71eae2e5c062809b1aea3c5c7098d3f0dde1c9c5ce863b0e66074c763816b1b620bb449686cb0e7203f471f8d1b135e13ac03d863913de25f4116876b07ae1d145c48ed1138a05d4696813c82eb2e5c0628d751e2e06047ec90051eae3e9c6c68f211e763d3c5d48b1313123eb426e8f4b1e5a3cd209ece3f173a2d8c3c18e131b662b3c6e2409b80f62e7409e85b5104a3e9c7ab86311c2634fc37787270c761ccc0e98ec702d636c4176892d0d961ce476e873f1c7e346c6318db50c722e5c4f780fd045a1dac7688bfb140a1d145c48fd9138a40140ba839f12fa34b404d41759e463cec3718ba9162626247d684dd1e963cb479a413d9c2634fc3778727173a18ec39981d31d8e05ac6d882ed125a1b2c39c86311dba1cfc4458adb114e03f44be807b138a40145b18b970c723d5c4128fa7030a3cb40ba8b970a1610ec03d89c5027905d67dc8d2d18ea2c545ff8c631da236d45fd8743140a2e2479c8f4f17522c4c7e0876502ea3c5c7908f351e9613745dd86471f920dcc3b8839f131e371451c86fd112219a44a841859c2634fc3778727173a18ec39981d31d8e05ac6d882ed125a1b2c39c86311dba1cfc07e897d00f6271431c8f57104a3e9c7ec8d2d18ea2c545ff8c631da236d45fd8a050e8a2e248028f571f4e257c1cf8185114e2e743c1863b1c262e5c4f78d3f17d2230438e81a107e9061678b8f211e763d3c5d48b1313123eb426e8f4b1e5a3cd20bac197171a139421d8437018a0fe42b688d718ba2adc2348c0308321f0c0c285ba82d703f403d81d3172e05ac00388a7118905ae5ce83a3158201ec40e89c516c620944538adb11161e142e588c50a1631ec4d5813d19e605d44c583630fae080c0b38757188104f6414831f0b6d03f603d81d3172e2e6407e8007114e231207ecb99114e231456085cb0f0a2b6c5ce83a300f60b7440e878313561a2441f80fd13160d8c42881670eae18b207ecac10dc22e745b1813d01fa12dc337816a827b2b0444582db15b6229c3708b6303be0e4c09e426f86d61c8a134c8e10a262e5c02e8ec7086a2e7406283d71e2e15b4173844b04ea344c61387e5077e37545b28324845b34b430441d38f9e) (ReplayFast.packedGroup 6 0x2b0c03d82b50012015c5cc88b10ac62b0c01e87a680f72e641028ba302b601ec310406b974a1e3c1894063973a023c0358057173200240178063173a25740c0838a80d700245ce806312ba1e0c4f98b25165622c451587eb0716059424f87ab107e1ad41c486a680c72e9402b8b99005e0604412805717322e8c5d2856d01122e5c5ce8783005e1054062806b07f20024458809b104a015c5cc8ba3174a15b40448437172e03141fc8009005e22c40c985631586018c15582a90c021a2434d85e702b618842068a030309026e04d8b69013e0ad41bc803d0181027e53b8ac31549026e4128ba3005e2e5c20a806b00ae2e642b68089018a01743c1809b0012015c4588a771586158a04dc37912e20a6c17d4063974a2e5c06284150ada01745cc811705f6049c094837902b618842068063095e12a429b855681132e8c16881c4805f222c00489fd15b622ec48e802f01361a543a9808912ba1e3c5ab8a2b0a5609cc58f82590fa61892044c09b0d72002444588bb13fa2b6c48e854100be02245d280090d2a22ec56d805717322e8c07b852916a20f6c30687fb11a22fb446185330d8a037c347409b801200bc45d8adb1116026c4ae8b57145604c4549409b80ae002444588bb13fa2b6c48e854100be2e64412809b172e2e945d1856d07f210dc062852907b60f442d889290ff60464391809f0596159c36a83ab01da11ba04dc82517462e942b68b970012222c45d89fd15b6247402b8b99156e031404d819709ca2e3428589290e460ad425f82d11616037410a409b80121f0400488bb15b6222c4fe891d172e3c6402b8db1156200bc6968349125a27bc69f803b0c660a84523835f05c213ac5ce822b104a2e8c7dc8acd173225f471f8adf0ed637142f682a51e423f64062878317463e9c429830f135630ec45084b50e8a0ccc1ac875905060ce413a85fb1fa2322c6d58f2d1e6900be4458009117627f456d891d00ae2e645d1802f0d2a1d4c04d895d0f1e2d5c15f8a2b091614ac1898b1f04b202245958b2501de30c43e9826d1761026e5d2802f011216245d1856d0d7200243a98695111622ec4fe8adb123a03dc2ac8b5103fa18343e9825913d623441e68bed1696202c29940898d7200245ce87830ce22d8c62284a2805f222c00488bb13fa2b6c48e854100be015c5cc8ba3104a2e5c017895d0f1e2d5c15f80c50626153c60f83790a720a8c0d1402f972e2e940448b97174a2e8c017805717322b6c1fc8529018a10dc2d880490135022602b8ba3104a0cea017c88b001222ec4fe8adb123a15045ce805f03462e5c0628ba3174a0fe4412856d00ae2e640048adf038e146c1e8892900d60bec3918089005d068e5ce878305560fd2077c56d0b6a09944e8407580ea2e8a047c0090d2a06b203ac08f00ea2a3a044cb6717be068c0d2886901de167404487f71ac90cee5cc8a8d09ca065c60f856d0b6a300c4e8405780ae00243c78aef0b4a257434b816512550cc644587c4839f0b4c0e7432599e6070a180ca13185d0bce13a833885df0bb4509833a80af2e8c5d2800900ae10ec2da835d158222c456d8aaf145a2da43e640578012015a173c76105ba119c7dc42d79f5a0b5a170cedd0e7e18c216ecb130eb50b5e5898fc285933cec7a842c39e721d22159cf391ea10a8639387308017002c398428fa0061c92145d00309890a0e802872484ff401416b4275a00a1312138c4c3174906ee0dd8b9a84df09c45d2415d8036057203dc1f900f509a63728ba484cb111419842618f0629f2127c523173d08b63298ba2845720fc5af420788760c02024c4e50091078631e8ba283bf0da41b341a18ac22e7a0c2c0130b7505d609a85ae829f16a420440f781ee2e920a4ca99173d04f60ff814e823f00ec31a40fd89d20a3a078c1ff0c4d039625985ec80770d24304400980762e943c78b57192e00243de8998801300ec5d289c517460fe40048b9701e2229c45e850b01c903c65d28b990dcd03964c981e0801300ec5ce8009174a2d6c3c78671107a1c0c5d2878f0f661ec434185f10da1002601d8b9d0f122e8c1fc8ba50f1e2e5c06285c10012105445f87ed11f9002601d8ba50f1e2d6c64b8b2516561e245d183f9001229f421088a706821684460407b82b615bc146808704c208aa01dc0e500f600ec2da80fd0d66047c5cc88e101e104e6146815f011a0272078c8a714122b6c44580a50d22186c321891e81cb2094072813d173206840c28ec703023f644708db115621c9c71f820512fa3cb40788fb900f62714802803b0c723d5c7d3813902ea18b411684151e2e34f4176892d0e6210bc0ef80e500f6271412780c9040e052460b424f827a2e6407281a100f627144708d7283bf208c68d89af09d61d0c5c4824f002a032410380830d0e305c36488cf16262ea40e98f4f01423ce435e83d701c6083c69681de849f23846b941df9aa60d4a0bac0e5027a2e640d088e1040a01ec4e2803b062a24c442e87d9182e074c0508dd48293093c6ea4139904a039409e8b990342061476381811fb223846d88ab10e4e38fc21b8f2d01e23ee403d89c5200a00ec31c8f571f4e051c0a182c102921fe409c803b00f6039409e8b99034223844e283150fb2305c33381d2827318b42098415081e34f40ba82ed125a1cc4319842f1a3626bc09c86e103be))) (q (ReplayFast.packedGroup 6 0xa44ae85bf094a207c14343af914a2e7c0048b9b13fa222c22d89251246073430b884310660ebc04dcba313ca251c0388b3701350ebe2da84450b1236b213fc27f12ca0eba0bccb971736184c0bc84ec82e72e6c5728a2302e50ebe1d784c0898b1e0c5b74449973e210424f8c5b0d1a1122021c043018a0ff41468cf90ade1d744d281a9059e269c23a44c38eb2322c14183b1098309d419c4139973e00246e18b9713de34fc71f8675130604e401f436587e20d9468444bd97460e0415b8803000a0de4283448997362e7437e8add06ee122224bc58b0a3a0d8a181c303173909364f2895d161a23a211fcb6311162b94489845b047e1874126866f0a66125a25bcc05056e17ac4f8853487072e8c3c18aeb0dfa2d8c4458a3909960fd41a188170fba1f8c22d889d180a27dc503899715162cdc2f4838289672e8c4a58b3113ea0e4c3b4892f0c2e172420d44b1972e0adc4e0800500be3382257c88b16ae2bac28e8423038512ae4ae8a9281c303845d744a9815e06a206ecd9d01b9129e5cc8daf15d912764fe8cc6893722c444d437192220dc224acda108cd124e272815f16d624da06ec3531a120b2406e4491824a048c544425d9b86097401f82d111f1123e18789c6869b34fc5228dc3173611841a689fb1a010d0650c834080670114019406b93fa22944f2806b11162bac6a885ea8917370c5cd875f1a5a0eec2304489977a14ca23ecb9b106e11f21cac84707290cce31c8332872b17e41ca44858a7a15e223bc84b01a111b676e84b90811002e005846981b224d21e8c3d11269119e3408bc708cd0f1e71f83c708cf296c4b744638d72288c158411f9752047a1b7c9ff13cd0ace47882b31e823d0c5bc8f35139617dc1b78d08889328b425d4429972e28240dd411f8b1a047a209c9fd0d3910261d38630877f3b7468583be81bb2e245d480dc877714fc5cd43a38756201c1eb8f411e862de41dd820e823f047c1d143f196aa118a1d1cfa705ad0b9e31c83a281bb322c16e80dc85af0b5c173828307e20ce20d2cedd03490d1e7d3834681bb0a3c1d880dc83b7076c2a6434785ae0b9c141834707e309d41d880c108ce3ee44b243e195ca17421dfc4070c6109ce2038d0906a60b2413943af9f9a0efa1a9cf2d075d0bce5be835284e72e245d48272823f348c3b08283067209d42b283b0822f37fc08b811e84e7322c16e827f07620bca077cba5025e09ca06cc72101b203ba1e8ca450dde1222060cfd301810efe7e985f484ff3f4413f43b19fa20302141cfd905050a3e7ec828e858736d416143af8e820b0a1d5c4eb05850e9e6da874287471d043a2403b807618ca1d0cd0f0c650e5e68b8f2287170a5436742ef914e2b3208bc2ef022d00e601c8ba486ab0bbc1aa421796d2085a0aec02302b90c461888ba487132d5c28f438597c62e7a1afcdcb172909861308b9e85df0bbc39e42e186be0b821b9c72f05c10dc6487854c86a70d4c1584211929628845968afa83d708440f5436b976a2e921b4c8b7197d0bbe17780ee8113281c0444287850e10821b3ce3f1b650d7656d88a70726037c6b543558fa225f408f43538dee1c3a1a7cba516ae286c596894b136d0d3601d8e1c86930e4c354434592c61aaa121cb9b15ba090a1a1cb9d0cd21f844df4131945604c21a0ca870db10b266af82c884cf099c3f840cf819e17ba19dc66d03a506fe50584150385019e0df8066866f20045ce4313915622941f043118b6a10ec2af430f89de11bc23a80db09520ad201cc42b00710c065ce82b116fa1bdc26542fb89de1252125c24b1739047e6ff8daf0692381c5cc811f06a62f3c5378dff14e22f3c49c8776857f07f40fd85c085530aa45d1406592da019408e42a988da0b441d8406580d2019410f42a59462307432542a182be292a026c04d03510a6e299864a84e704d43ce842884db07f40fd8af684cb28c45394259890a2e92125c79d066d08ae5598ad1197508564538a9a839308f45cd883b14320b8c44141c792861aba0e2cb9b1782360c29941ad940e279a0d2c24b1e41068e50d8656822f045c0d1866113f6047a0d1cbc7022d06561868310832728ac5e0415b96b62bac44586fd072a29fa093cb9d0dfa2bac6bd83d8822f384c70e8b9d179e2d8453840ef8e421d52076c9350ff9037e50488da81bb0a2c19c406b928e2d8c03540d986020d22060cfd90bf502a60048b9e813f0ff444c408f92b60e8203ac8a7112901ae44589fd0cc900be0548596801301ac004802f0fd101ae03a808f005e271407b800900d616d421d894713fa22ec4458adb013e2b6c0388a2f1589027e5cc8181159a1f7c4f280710137173c1c1408f973a2d8c01780090eea1e0c0358b9700ea251c062808f173213940c0854113fa222c56d805f0cca026c2da86dd079e072427e409b8dc23264038408f973a002401783a300e1022641f885481072e945a488d280f723343a54075801200bc45d834b00e31b84402406395ca313a02bcb97018a2a8a017c009005e015c103843b0645015e017800914622eda017c057173200240178063030201aa031c07100f62e8c0048057173200bc035806307f2036403a407180ae018c004806b173201ec0ca8205174615b41fc807105961f6442e80831ac901ee412800900d6015c5cc8063174615b445880890ac6) (q (ReplayFast.packedGroup 6 0x9e45e8411d810225741e28b950b421152040c319003e2e6c0508aeb023a063c04087150826054c53486f307b1020608e81fd01420f741ed8321172a0204507411d81420f741ed8321172a056409d8b97079e0f7400f8b9b0632073402f839d172a028408e81250246222c2098aeb11562d5c25582cd056a056c4ae831f06422e542dc8993004a1f0c4b48ab482b72e746bd867d02b505665d28dd510a211343e18247057a01c45d1415383fa0f741ed831f06422e5404087c3088e054c5ce87990b6d04ee18c801f10fa2e6a094c4e90ad501b65d183f900d9007e00f8ba5129e27f409d843b0012057c272856f08de0b645ca81490b6a07645ce87d7117204a45b48d67042d04ee0ec8b9d172a0c8428582f10ff504a65d285b5172a10ec0f68ba3075e15d200fc01f0d321a5c0ec8b9d02ca25741758a6c803f2e542608b97018a07645ce879916b60024146820703b22e741da8b95001207645ce895d09822e5c09d8599018a1e645ad828d07f203f42b980fb11d20c4457e812906f2056410f81e3003d0ed61088ba2840f057c2728207076a2b640fc893712ba0a3447481ed13da2e8c2f38093016113060ec8b9d0f3220f419b8b5b12ba2e54004828d02be13941da8ad90982166410f88bb192a2bf429544c180120a34272815f15b2081c34a81f9192a09042a941d983b207ec3cf8ba4844b1e1c2fc871883b300245ca882503b2057c1b6856f0afe2e8c4a3890283b32e54004828d004a057c2728ad90321034e004828d174a16d45d68055974a021c0648dd5044a08e42ad4025898210ec5cf8a31177e13040ec8025172a0c8421e843f10ba19145cf843b174a0ae45ca8055040e2e5c57480d31745130607f81f90afe15ec5d18947120507e6272815f15fe24da0eccb95146210ec32a8ba503f22d5c4ae869315ad06be5cc81d9035d12f6157893116f512de320821f0afe07f434244b38ac6127e61f8954893702f40f0424f83fa07ec12741af89be06ba1dec49b173502465d18091077a0eb223ecb9b15d62e5c30f8841167e1932039c3ad12fe01cc5404099972e19c404c8b7d047511c6449867311c905065ce814110c111665cb8b9d0ce2119422c43d388760c642388b9e86e3203446f82b70de61afa195cb2707022e6c44586fd05b6146423e837113ee281c25b432786120cac19383d289372fc446a4495973a0ac45be866f128a2e8c1c0866f189a15742bf85210ca212f219ecba516b60cf21eac495174901461bc805107a90f7e5ce852d1c2a37fc37780c70d9a0f7a24acb5b17dd0a0614a8b70812f2d6c37b849519a900260048b94803f008c00f801b051a05640cb821f050217cc04b449582c22f22241c2ed1736370c32d849488af031c2aa8bfd0cbe30ba1efc2ed0a290ebe5d182cb0f9106ce0d989390bd501365cc828d007a013452140f5811a048c07a43a39732139417443438af6115a188c0c507f203d20a4c56f180102b60568a78815302a40a48b9a85572e8c1fc81e081ff31ec06d89b4801300245cf40e181fe041c070424f849e2e72143c43b149d09fe2b783108457322c13f4193973e00245cd83a3173e00245cd84d308761e3c4538ae50b6a03140c98029018a2e7c1558343050e27145d14193973a173441d819302921a245cc829509ca08ac25943a390fa2e5a1a1cb650b1204c2155c0c5114e2e7c0048b9b15ca16d42598029018a2e7c0048b9b114e16d462e87111416232c15e84ae847b35ec11e8b46850f10ec2da87c711ad086606288d718ba22ac0df41d1818a08aa014cb9f00522e743c18009173635ec1438b9f00122e6c0148bc3172e2e7441d87830dfa132c10c85cd0c222e8c4a389e517362e7c41d87830d121eb43d7890903a10a1e32587a50a6508ae61d822a84332e7c0048b9b00522e7c5ce883b0f062b941308689093e207c10c422b8a9e15b425342198d321a5c4fe88a50b9a2e743c18a69109a0d0c33487e1169e30642108c70808329d45c140298052131c0f6402989820ebc78c8ba3173e00245cd8029174e34fc52286ef172e27bc458822b1b8638fc1ef83f902ea120c02b84d713ae127c70a80ed147e0aac41988431a362e0c67b828709362f6c2b18db100822b0c55e8da11d8e08642d589af1f723cb41d18d2d1f4e3c645d18b9f001209742618ba307f22e7c0048dc31c7e181c01f809305a21fba261c3d707e223c42614483973e00245cd80291162120c57289fd098e104c4608b511632234447444c39e6a0d646d584c289af2e7c0048b9b00521a5c34c829a843315b45cf821909222a244108cca898f00a43e08b9e89832e7c0048b9b0052306a253cab715390ebe1d78ba2894b0a340af8093187602721d7cb9f00122e6c01481750a522e7c0048b9b0052306a0baca310c9500a65cf8009173600a45d38b9680530ebc5d1894713ca00a45cf800917360dbc458807f0dc2127c5868b690f161e4c0ba8689016e105c361445f96962a421d7c029173e127c0b280f680532e7c2da80291746271421d856f0abd039607287791b3900a63088028850f2e7c5cc881d11622b045658b69145a117c47a409b9b86129c5cd4029973e00245cd88331116073445289fd08b6248c49280291086185c04d4029973e00245cd8833108607343a388a513fa222c22d83af01ee222c4fe8aeb173e) (ReplayFast.packedGroup 6 0x2e7c5ca81271436059411285f917460fe42b980930fde095c215816900522e545d180930ae60fe41d687ef017a0b6444581fb003e2e644058473026237241c580bf014e169a0b4cb97018a2e8c0498b9f02620e2c03941318afa02aa093c12702621b9c5cc4131801215bc0fd843b172a0a3427280ff02be2b642cf412782622e5c0848b57172a2e7c0b285b5173621044c2812702b6094456e817912d60adc3338cd102bb07a44d0415b962218aa0a7cb9517320a342494131972a264c098801f0dce2e62098cb95018a053c0a581591746252c084802511160a8c5ab85b51882282c331890b014204c41ae41598e22232a0a7c14f172a03140c4856f03f604245ab843b0b6a2e6c0ad8b9b029e04245ab85b512961b9c0ac415b974636b46ba83f90d8e0fbc04985830b0e168457883f70512222c57583ff095e055c26d8b2108190566575888b0ade2e540f981fb08762e6414684e501fe31ec0af8229095a0ad40258b2100060a4c1c08cdf1439054e5158c0e829f2e545cf85b503260c641f689c5174504fe6cc8af4805300a45ca4127961e18aa08dcbd30cf60ac2084c1fb0b1211142da893e81f32e5406488fa81eb2e945d182c7048d03465ce8b9717aa107a048cba50b6a007c5cc843b04fe1f5c5278b9d03fa080c04889cf128e0e1420283af0f922e5c06882d91582227a048cba50b6a10ec527820310a209fc5ce87d7071215bc44588a500aa169c1988b97018a07b45d183af0f920fe44f48adb08ee0b440488961037d03ce2158ba481c715cc5b28dad13c22e72040c77306e9015600f8b9900aa2b6c562405596d22e7a012c5b50c220f4c5d1401f973e01545d28025172e1a5408d801f17362e54040859b031e2ba40b48ba281031e843154055972a00a40128b970d2a01540fe8987174627e202ac01f173600942cd8b96804b046c0508081003e2e6c5ca80c5004a2e942da8029051a01545d183f9094227a42b98093011601b45ce866f01c62eb415781fd09321e9456a40e3833600dc084864480ab00945d2843b172a00945d2811b014203146ea80f301c615fc2da85d50abe0e1c2f28055004a2e945ca81ff01f20314040801f1736000468983170c8a017c572841c80ab007c5cd8b9d1076049c00f8b9b173a20ec37c833f003e2e6c5ce883b03821c1c09a812f004a2e9434480e301e62ce459a8b9510f200a4062805513a6277407a4127961a0cfa07cc0e301e62ce459a8b9510f215fc0128ba5005216d406280550236028400f8b9b03363754424844d175a00042af83870bca2e7441d8be10f4a1a244e989dd0d2e2c3437c8707038203d62de821d12020bcc52486db09e63444415882d0b020ab419687ff065208242ca888d030503ce071857f172a00945d280290b6a007c5cd8149087626d416c80f303362124137855f070e17940008b9d13ca20ec5f0868913ba2c3414b86f90e0e09f410e8ae1168a1174279872d02b103ce0128ba5087602042da801f09ca31ec26c80f281c700945d285b50102007c0718c7b09ca10ec07a80e3172a00945d28029087626d416c856f03f216d400f8b9b02be052414680c500aa046c0cd8849141e157c000849903fa2e743d48b090f4a20ec0c5821f060203e464a40f589b203ce5d2856f17360b942af8a4f16ca11ec5ce81fd107604fc3d285330485038e00f8b9b03da246434c8ad4812f098c04684b6804b025c01281ed12321a6401cc9570071025e00f8b9b01ea025c21d8b95018a009401480ff0ade0a340fd80e303e606441bc803d01e503d65ce883b1499025e04b8025044a2e540628029051a0fe404980fb0ae6007c5cd8c7b15d21e0457280b1094e109a04bc02500aa046c04b87a106d2093204bcb2d1386265454f4025972a031408d8081003e2e6c5d183f9004a00a40a780f5055601b414680930ae60b645ce80fb075a1e6433787a5017a049c04b87bf05f231ea04bcb9d0f321e9441d8473012e179a012c025023619bc3cc801f17361e943cb40f5818a16cc20c89e8804b2e54062828d17460fe404980fb173a01540a980f502b600920a9cba3172a0a340498781173900965ca828d004a12640a982b482b71e3c59788dc80ab257402a81fd174a16d44a384c9174501565ca8055003e2e6c4ae8ba50052251c0368b9d10762d6202ac055003e2e6c5cb89db0c5501565ca895d174a00a40ad8795173a01544a38ba282b72c645ca801f1736046c0d3895d03fa2e5c4ec81330572216c022815b174a16d41fc85730faa2eb20adc9471745015602a8ba482b31cac4734153905e16e40ae413b82be0db208dc11b174a25745ab84a28237007c5cd811b107604ec21d856f0b6a155c13f81fd084904ee08d801f173620ec526411d8336032c322411b823616d41c4411b803e2e745cd811b023a2e7208dcb971402119413f8a01003e2e6c4ae899b0b362224215405583f60a342da82470ae620bc02a844c81c7251c5ca802903f60a342da801f173627b41e0843b143a15bc113805b0d5a08bc11c80e30b26072c08d411d972a00a40368947094501b6062828d174601b41fc886e8103007c5cd8b9506420c7c1e283db010213fc08e8ba510a204ec5ca801f1736020427f8153057a1e5437b87c313262d8c3174153803e02044238b63115e2d1a09dcb9d18662f645d185a11116)))) (q (q (ReplayFast.packedGroup 6 0x1b427d424b80da121a07bc06d01ed091e3738ba4848b22f45d2424395d22e92112c5bf1749088e1ff8ba4844315445d2421d91fa2e9210dccd5174908660368574842f23245d2407d80fa2e92108c37d174908364a58ba4841301b42db420792962e92102c93b174907de4ab8ba483e701b46b941eb80da209a0f4c6e71749078e036824683c301b460b41dd80da32420ecc06d18790736036855e8397134c5d241c38be22e920dfc06d175906ee03687f2834f1bac5d241a38c4a2e920cec06d05c9066e03684f8833301b42ac419588462e920c9c963174906465928ba4831f25645d2418b96522e920c1cb53174906063d18ba482f3254c5d240a38f422e92017c591005e028a0bbc44f03ed05be5d285b50ef62e8c12380bd089905b61438ba482d32e940b6856f02d105b621d8ba482d32e942da855682cb34240984043972a2e6427a815f0085058650a887d172e264c193815d87fa229c1e4870d11b223020adc8271739054e5d287a312b22372028c06d193a2e745158b9516ae252c15f86371011006e00e801b172e0314028414b886e2e7c5bb873517162e5c20c841105f62eba036c06d114e23f209fcb9901b623e209ec8e1051a07ec2b781910292081458b84bc82633cb431c8500819f0b2c0f040bf973200f43d340bb973205242b78ac30f4e00dc58b8d4912aa0d7c57c4073972e2c6c5ce406d817601cc5cb806d173a2e7c41e8799067d02ee0b28b9e80e72e5403980bf173e02ec5d1800703022e6205dc61100e5021624d83ac80e701b45ce8b9f0f322d6c2da8b9502620314042819507f21b1c57885a110a204fc5cc807312962b2421d887f05fe2ccc0678073129604fc09885b5172a031404286c710a20fe42d08af1012615cc5cf813d017e067409f8b99026216d45ca80c5010a2e7c03982ff0876252c00486c710a20fe42d08af10ae601b45ce87990176055c66b815d0aa605dc2df8ad3050a1cea09ec14b17320bfc1fc85a1017e0674004813d129601b45ce887f087615cc3cc80bb05a2055c66b815d056a154c0bb85bf15a6000c133873a82970ecc4d885be819f232c06780a10b5a25cc4bc890502a6249431f820c80e704c40428b95018a1b1c0398295173e01b45ce8165135501ce1fc80bf0012024c2b983a910a203140558072827f02fc0048b95010a04c406286c710a2261a042cb9f00da2e745ad8ba3129604fc0ad816502c22e8c4a5806d173a056c1988b95029610ec56480c5017e16d450586e71732142c084841b06260c7c428808510f2286c56d816c810b03fc042853a82c305845cc8211111631ec56d88a7064905862df89a9135a2e7c5ce82ff02c2057451488a90a1d05865cf8ad315ce301c5d888310e1505762df888b173a1e645ad891d0386249437a821b0e750216004856f0b8e055c042415b8b6a02fc5ca815917321b9a0acc0090176052445c4153856e180c0a988ab15820e320a9cac117ae079c229414b972a04c42da8b4c827f01b45ce8b9f1746252c5ad866f189a1e640b2867f12f621c2098c9fd12ba01b45ce8b9f0f322d6c0b2860f072a222c2fc839b108e2b8c2d382b10df6007c5cc833f0dae20c445d89df15262b4c12940bf817e2e7a068cb970d2a0342093c24b17a5042650589fd0c59029e2b7843b0fce029a05fcb9b00da2e7441d879902ca0cfa053cb990332053a036c0a7173e01b45cc8127165a2aec1228152814f029c5cb812700da252c084813116ae222c5048adb07f618540d140a7972a029c09f80bf014d04fe4c987c2817f066442c81270876042450d80bf02aa1b0205fc17702de24f45cd40a782622e5405381091116049c03680bf1296286c2da8d9715b6079c1b0862d03ba282c177880c82632e5405381e5172e04245ab806d024e286c5cf8131089e03c40fb817717362b746a28a7311121c62098cb970b6a2e5418c812700da21e4596894b173e0594668813f03ce164c0a583450261052e0368b9512962d5c4b3828d03f6049c50d89bd101a1b644a0413f8b6a2e540538b9706323344343800100da16d44a58109172e049c50d8b9f02ca04c44de8bb907a62e6a098cb970bfa1c6205fcb95017e052c09f806d173e001c098414b9732057c6bc413f821216d45ca80a7017e2d5c1fc806d1296049c50d85a11116056c2df80c5169a2f5c4bc8159115612845cc8ac7071a04fc0a58b9a82b72e5c0ad8b9507f215cc049806d12962d5c0b089b107661684331866d024e118c15e82cb10b9056e5ca80a7017e01b41fc85a10cc619b4050808b024e2e7c46582bd094207ac5cc408b8192022a05fc06d173e049c3c78c0c80db16d45ca80a7174602f409380bf172a2e8c036861102b901b60ae815b17322e540c9806c82c3222c292415d973e0424093816517362e5c4208aeb14362d5c542842882b72e8c5ca83f9014e04240938a1b173e05942da8b5702b62e540938ba30b6a029c05e80be82b72e6c1118131111616845758a851896056c10c851d0845056e5cd8b97108206ea098cb9f173604245ab8b9507f2029c0938a1b02ca16d418c86111aea0fac5cb8a0b1082056c385876310be1ca412881fb0ae6364c110816106e2199c0ae40bf972a2e8c00482ab0ae607ec0a583af0b1e11ac42e82af0aa608e404540bd801e00441908350814f25745ab802903f6) (q (ReplayFast.packedGroup 6 0x2e6c15280291eae370c7d38e3f172a3c64097812d0266316c5cb8d3f13de03141e880f501c200245cd812f00fa2e8c0998c5b172a2e5c38880c5116a00a42b68c2702aa2b7451e82d1094903d676e863107962b940248db103a234b455b8c3b1f72068401d8cf7168e1cfc68d8e1504ba12e4036898100863b1a074c28d1729039e00484c51735038603e8ba3172a12840a483af105e0aba069c07d174615b40698b9d039a28c45ca8c5700122e6c0b58ac3114e100c221844110ba0fe4049828d010a057c026809c81a701f45d18b9501c22e540698b9700fa2e8c06b84a102920ebc41782ae81c32e6c00484a102920ebc41782ae81af2e7c41d8ae5172a03142b680290f0631746ba8a0b01aa28c421a8bc081ab07344f0886710ee313a069c93300fa2e8c5ca8009130e0ebc4178d1280fb2e545d18093051a03545cf815f04860fe41d787c905a2034c5c9807c81a72e743c085b900122cec5cd858501a60334062862b172d01f65d18b9501260a344358b9b00fa00243c0407d97462e545cf824301ae01f456188a7154901f603e8b9f107a0cfa03ecb97018a01f206bcb9517460a340af8b9b173e1f2416883f90486033406b80cd174615ec5ca80930012087c41e897f192a095a06bc07d114e2b0c552407d973601f45d18b9501262974146815f0af6002410f83f9172e229c07d8c9b08ea2b6c61f407d914e01f206ac82f1745034e4bb80fb1645033e1ac8292819300bc0f680859746024c2b983f90109022e2b78ae5187e0f2c09f808a818f36045cd408b893e2a9a03ac1fb0a8901064d68b4f189900ce0208228805f00bc0f48b98805f22ec00f821c802b098c10f4013972a024400a8b99002606244a74013802a2e645ca8091172e01d418f832110a200cc5ca8009051a16d41fc85730026092c063808b1b2606ec0698b8110ba040c1f38107005d00ce5d18033174616d40508a0905be133c0ce403380661f0c0bb877b173901d600a8b9901d2065c5ca807502160434087811302be06ba03ac0e1002a2e640ea80cf172e2e54146807507f2039c5d180f5198501d644580151732075406785b5172a02445cb80750c5a282c1468b9f07c6032406680d501ae11340ce8b6501ea2e743bd816f0f7207f45fa8bd501f1038600a8b99172a16d40488b9700ea18b4070877b04fa2e72070c5b5172a2e8c1fc80930ae603f40dd80e1075903e624283ac81eb097c14e40e9972a100409440cf802a2e645ca8197074501d600a8b9717322e5447087fb00be0b5200ac5b5002a05b2012c88b16061ac40e9401783f20ad200ac203172a02440ff81fb173a16d442880cf0ef62e5c0628b9f000e005c0fe888b002a04245eb8c230efe102c0128b950b6a02440fd8b9d03fe2144067888b02121dfc6118b9f000e005c0fe8015000201d4158402586b60abc56d8ac1004a0ac403ac53315b601d43768c46819f2e545d183f9019e0d42065c5b5172a2c04063403380662e52063c5b5172a15cc05e81be806703246ea4025910e0ee401983fa802f2e5404885b5061a0ff407c8017172e0f8c065844d01ea0a140fd877b1739005e2da8b951699005601288a901d22e5c15c8b95012216d421d8015004a22a40748b9705722e5404885b50012052456d8ab91432031c00b83af188221e43ab81510369031e0cb843b1a260abc3b38cac802b2e642ff8ac704122e5400a83af10f206d2012c00901d22e5c0128edd08763e9c4548dff1a7e1bbc0638b95018a0ae40488f571c7e16d40d9843b00122e540a489b505b2062456085ff036906ce5cc8daf158217fc176855506e6346c5a682d702da09f4104819d040621445ce8e13075e06d44658c41112e01d479682d918923c5c505888b0c72201c38b81b3146a1dfc5c4848d179e23c427b8759175208aa0dac5b5172a2d3416b88e70f86079c5eb4189972a0024146815f032e13940da856f087607e40a481890b6a029c0a781b118820234286847e81d304cc096812f173e2e5448d8b99032e03a41d14013802615cc2da81ff037d02ee0048ab901750a3e5ca847083e300240f8413d972a002409e42798b6a0f4a0accb950b6a056213ac3e1173501fe4f8807e834306845ca427384ea09e414740dd920e0caa04cc099173901b606e806d04e507460e88b9485f712445ca4025804a2e52026c04d172909de13b8b9485f330cc5ca4141825e0502179c311172905d621d8174822f0d5408b42f189a22e4a045c08b17290bbe4c98b94825316a4094411d86420472175c61117290b9633b8ba485af110c03687d6834b0d940d240a981522e52165c5a517490b1e21b8b94855b22a41a442ab930205960b2811e84573e9c763863113023424098822b00ea13da151c05503d90a5e69d8130822f370c5cd8aab022d0a4e645828b8eb209e41d8827584ea0ce2144cdc51736002435142879b8a2e6c0048dff065d09d6145806d04e905a6036816882df01b40b7416d80da05b2142c06d02d1056e036815a85071b9c5d2405180a22e9200dc01b1749049e0938ba481a701b406940f580da03d2048c06d012108ae036822a81df2e9441d87990f4a03bc508403980722e9213fcb5b174909f6036827e823f01b408f427980da0a0a137c06d05ad099e036834684b3306c5d24257866e2e92129c06d04b109460368528849b) (ReplayFast.packedGroup 6 0x2e8c31c8f571e2e38fc3188edd0d1628fc39f880717120b7413983b11916094c7dc407b988e301415b84b113ee2a2c29a8833006200fc5d1808300122e6c07d80f5005221f469f8a450dde28547d38f2d0c723d5c78b8e3f0c623b7451f873f100e2e2416e82730762322c1298fb8808f03ec0048b9b10fa34fc52280f5010600fc78b8e3f1b862e540768d1b02c228d2018c6fd11e62d8c37f84810fb62e64050866f022a071411882490a9100b604180fb01ea00a40048b9b10fa34fc52286ef173e28547d3888b1e5a229c01f8ba30c723d5c5728f171c7e18c476e884507f6031c0188659147e23c4016873f1752201c19a82dd04e60ec464582531f7100c60048b9b10fa34fc52280f500522e545cb80c5007e3c5c71f8b9f1b86031c0768d1b146a188a016c9f7141603ec5ca8009173621f45cb80c5173e020c02788a7112200fc5d1807f15ca3f247e584f7096a138c54a8125005a00c4023807910661fd402f892f0e1215341198a55115a2aa44cb88d100f503ee4538b9f00122e6c2e680e8801700246e1800a81eb00245cd8083114e2b945538ab301bf2e7c0048b9b064602dc01f8ba31a5601fc5728ba1042e0dac2108b43082e08b45d9408380122e6c0418b9710f9020e01f8ba301ea2e840048b9b173e020c43680df01eb00240418b9b114e2e7c436827d01d1020e0418009173e03d413a8b9b0b9a0b34453803f174601fc5728b95018a0d040278c21087603dc49788c100be282c08c80ff06f103e60048dc3172a122c49340f7924a248c1cc8421166e105c22f40f58106229c13e80e9807e2e7c0048b9b173a20ec1c14083807e2e8c5d0808301bf00fc5d18d2b13ea0e4c5cf800917362b944538891168628dc5d94083807e2e8c6958b9f064600245cd88d30106060c57288a700fe081405b84211686069c116898d13222472042cb9f00122e6c41d86de80db046c5cb403f80122e6c01f80f910d603ec036843301d101b65cf8009173600fc57280f910d603d45ce81cb010a01241918b9501be0fe403680e917560bec0c280f681f72e5c5048009007e2e7c5cd8323172e18ac34685711082187c2ed40f9807e2e4a07bc2a7018a0fe446b8a7b0f860a6464040f5807e2e4c5cf803f00122e6c0738323107615dc06f8b9516ee09fc57280b7114e0fe4435833d07aa06443db8c790436282c3508421122e18740ca40df807e00ba06bc3a7058618e4228406d807e00245cd8ae5114e037c0748009173600fc5cf81cb010a2b940248323172a01b419f86891a3a0a541fc80d703862e5c61d857b16cd03a60048b9b114e2e7c5c9869f157a1e4c19180b7042e088c445827114d627dc40840df899a30fa06bc085007e01b45cf800917360c8c68e8b9507f21a2414a82e515ca072c024854f114e21ac26a81ab17562d9c1db8b97058209d406f406d801200fc5cd825900122e6c5cf8843007e0c8c05b806d124a248c0d18b930d0501b65ca83f90b42229c460403f80122e6c4538029172a0fe443e8b9701ae00246e18b9b10fa34fc1e88b95172e27bc04280e900da18e47968a150ada3e9c4538ae500523d5c71f86311dba0f2c15283c900920d2c6d88ab31a5a2adc01d81a11a361cfc07a8b9d1c2a1c4412e84b908122e2401f83bf1a1623c45d4826f02620e5c1cf82d3063a057206bc0f917ae035c3c28403173a2b0c388824d0056009c174403f80122e6c5728049114e38fc6e18607011600fa07ac6e100122e6c5cf804f111601fc6c18d4304c22d1c5b18363082e06e2074cb9f01ee2e743c18009173620ec01485b5172a229c4998b9718ba282c46083f4810b2e7c0048b9b173220740428605173a038407b8b99010a0b2a070cb9900122e6c2734085973200245cd8b95019a038401480e911ae22ac07a8b9715ca2b0407d80e1172a00a45cc80e907f22e7c06683e71416235c0048b9b099e0774042819a81f72ab451880f980122e6c12880d7173903d65cf800917361a443468c350c3e282448640e980122e6c2da83ca81c307a45cc40d5973a38545a040d380da2e6456088a70ac5033e2508149122902ae5ca8ac30f4d02a60558547016225542b1408595ca07f45fb8531173a20ec06a406d80da285203ec00911c2344c4c3406d80fa38fc5d18b9f172a0fe478c8fa701a6038400480291736370c7ab82a500da2e7470987830c76275c054883b17d6039c5bb8db11a5a24d45c282951562346c3c880cf13de229c55b8c3b19ee021403e8ba3173e034c0708009173601b45ce80e7052a033c45382a503a22b0c2b140859f72192c56e8a2d145e158c37e8c5b158634bc69f834d01f20c0c5e78ec70bee0c144ba83d706ce0212067c0e100da2e740048b9b13ae2e7c3c18b970ae21a3414d40859e320fc45aa82c906a62ea4067406d973e03840048b9b01ea021403e8ba301c200245cd806d005215b45ca88a7018a1c44613815515ba28f416884a4810b2e5c639868d053501b607080091736229c40a80fb172e034c070800917360f2c6d88dc31a5a11a4572807d1746012445388150c623b7407482a500523d5c7d38e3f172a0fe478c89ef018a074455b8c3b1f7233dc51784491a7e068401d873f1a3603e47638c6300da2604042813881f700245cd8ae503e103e65d1856d039d03d6074807d01a62e8c5cf80e10012))) (q (q (ReplayFast.packedGroup 6 0x2e6c0048dff1b8a034c7ab834b0e6a34fc6d0871b190a2d540d282e7066604c408f4029801207ec5cc828d0079009e5ca8ac3158202fa012c009029223840f94003804a2e7c0698003172e1acc56e8dbb004a034c3708003172e2b745a88c5a804b01240018b9f01a600943708b971082187c1d28a09123601b2012c03f17322e7412c856f03f62e542568003172e09645cf88410ade00fc5ce81fb00922b74069861f114e0e940158199162e0ae450486e100d9000e5cf8259007e01240218b950006002c5ce8029062a0c6c3ec8357082a285406988ab018a2b742b782ef004e24c40cc81570b0e160c01580570232038416380248057174435481d30cce0e4a012c123091d000e50a80430052096401f8b9d172a07ec2b782ef0006009c0cc83cb17320a34113823904b200fc5ce81fb0ade06642c18587172a031456e80d3051a057c163822704520c3c5fc89c7045e1044541812106ae0092013c8ab172a1e1458b802b08062b0c01382e8800700fc5ce8a1504b207ac7dc80430052014c177856f03f618c44558f571c7e2e540628049024a000c7638dc30de210bc6ff832f1c2a2e742968bfd1a3626bc06986391e5a3e9c5ca8a0b14122bcc69f8edd148a318c06a80d713022e2420388f11752322c3b08273018225940988d09072e3c5c02c839e800700d45b280d30dc2222c0248add17a2028400188410ba2187c33382ad06761762001c88b16ca140c001804904b200fc5ce8add01a62e5402b8391092e017c1c084f10de6082c380403583321e1458b802b08062b0c01a82e880b3261c04d8c848087034c3e081ec8053014c06986391e5a0f2c6d88b99007e2e7412c81eb1f7207ec2968f571c7e01246e186f11c2a2e547638631085e01841e58b9518ee10544538b9902be2e5414682590ade012401f8b9d15ba010c01484b3033e027404680eb056a02bc02c40619dba002c43e873f1bfe261c69f8f17148a36841ef8a35100e225c06a82b30555014e12c803f173a2e546468160809f229c422404984b200fc5ce800903f62e5450a802d0792229c5cc8ac30ade02fc045859e807b089c09e81df1732007402980bf03ae00f427780b900f100fe069803f193a2e7a023c0ad1b71010e25980db1479010617e862c807f2e541e58b99007e0a34069877b172e03145cf883b0dfa2b74021803f00122e7c0208d7a8087010c5188a190a66006430e80490ade057c58281db017e11d40d88cf50eae06f4033404396c61bf456e84bb10ca27242ee8a2719a6290400c403f973e360c01f80410112034c03f89d707920a6c559888b173e00245cd81b70f1a063405b841713463132020c1fb07962e645ca856f02be07ac05982f1178100fe5cf8d831af60292014cb9f00522e6416381750ade057c4208b95051a034c56e8a33145a12cc51e8b5101b62a840fe822700de06640568105056a2d9401e848900b2161c0f781f5134e01841f9840f06f60eec218861914ca26c40b1402998e62e7c346869105350066004802903d62e745cc81590ade01045ca828d02be1b8401f8019004202344b6806f043e14340fe827b00d2229c1a5814b172900fe5cc8029086a15bc01f88a702b2158a014c041173200245ca828d008607f4023802905422e842bf8902808f01045ca80091732010c0fe8ba11206011c2bf84ac808f01045ca8009173e2e6402183c3030207f40518c59173a08a45d089030ac608042bf803f057220e2021c04117421702020cb9900122e54146815f1746034c049857b00520d0c10f807714b900fe5ca8ac312aa02fc2ce403b9732065c0a7402d95b610b2014cb5d1729002e00580290b6a2e7c014800b007e2e8c5d08254805300245cf8b9b005231cc3468691014900a60048b9b114e2b945538ab301be00245cd8b9f114e010401f8ba30c7200a47ab8e3f00122e6c1e58db1172a2e5c4f78d2d1b8600b449a8d3f0076346c3188edd03421cfc5cc8ae5042a01244538c3f1e2e010c0f5808b1d8e28d47dc81391e5a26041d588f102c901062e680e8806304c408f402d8012370c06c400b973e00fc5d1807f00122e6c4538ae51c7e21f4445804f1a7e29140168147029a1db437985cf184203dc07c88c10e0a27dc10083630016083c042866f0081002e5cf8083142a3e9c07a80291eae00fc78b8f2d174618e40058e3f00122e6c43e8d3f148a00b43b68dc307a22b9437980f90742346c170880717122e5c5ca82cd01f603144538c2100fe013c07b88c1141624bc02f811906f2048c09285cf11161c1410082bb1122051c27b886d0c623b742f688f11752099c16e813104e634241d8898119163b1c7dc83fd09ea0b3c2ce83e508720c22016c88b007e2e8c0168a0b00122e6c031877f114e22441c080fb01ea056c0fd888b007e2e8c0048b9b167a07842818496805b03ec07a8029172a00245cd887d172e031401f8ba3114e22441c08b9f0dc2013c4458f2d0c723d5c03f8ae5005a017c30e81190d8a04ac03d8ba911e2011c58e868b124221cc11f86d3096227dc5458535173e00245cd8833172a2e5c08c812b009e2b94018407b972a00245cd887d172e03ec062802d00be04640918b9f024a33dc095803f17461b8430e86c5009e229c448807f15ca01ec0418a1519ee03ec0048b9b10fa34fc52286ef01ea00a47d38f2d007e) (ReplayFast.packedGroup 6 0x16d41758b9719a22e745cf86fd003e023c22c400580020c645ce85b5173e2e540028279000100165d182eb172e19c466880050e9a007c5b1808f08b1007e2da8b9f172a02f406581bb16ca09b2002cb9f10762e542e2802311ad00060188ba3173e2e7441d85b5172a004c575800102d207f45ce8b630ef62e5c4838943093a2d32000c031174618e478b8f2d0026370c5ce877b1a7e0f440058dff1c7e29141b98807000a384c37784571a362e545cb80c515d6222c5b18b9f1af61bf476e883b0b6a007c51a803d1eae23c47d38359175210ec2b7884f0616241c30e80210026213c02f80311746002c5ca80011292228c06e8b99051a052408e80a7055d00865be89430382071c1c9838109ee21cc3698cc905ba31ec5cc8daf090608ac7dc8a571202311c4aa871f14160a3a00fc01f004e2e6200ecb9f173a20ec1204005800a16d45cf80131736007421d8031174615bc07f8b9911162bac1c48021006607645ce883b0dfa030c0e382db12920b8a019c01317362e7c01981fb02d100ce5ce8d7b038900860108013173605140a18617009d00862b785b5087607340108b9d00260ef2011c0cd008100860098b9b172a00cc30f8b9703c9007600e8b9d04f90076009801d173607ac2a1401d80262e6c2a18b9f107600c45d1887900662e545118173007200745cf801300622e8c01b401d83ca13945ca80c500262e6c5728b9f114e11140188ba30042008c00e85b5001622440a48479051a0b1408882bd01e207fc0b8898b0c3a125201ecb9b15d6072201cc0311746004c5cf8b99006f2e6c50f823c80672e5402a80c8806300c45cf801880632e7c5ca8031003e02445cc8b9b114a00dc5ca803101222e6c17580c5114a16d401c832113d2282c445845b087600c45ca809117362e7c1b78573003e2e6402a85b503c6038c0194039972a00c40488b9b15d603141758b9f114a15cc00f8b9900aa16d40dd8b65007221440ee403993d2282c1b7888b08b600e4518844505f22fcc53940398066078a01bcb970c3e2bac23e8881124231b2019c1cd03fa093c5ce829f0be500c62da8b9507f202f40188bd7063e10ec10c4031972e16d45ca80bd03762d940098b9b006207ec4c280ca80632e6c5758b9f074a2e7437e8377168e0004443821904960992016cb95010e006421f843d05060442014c38f17422e4c31b401b95d62e841c786bb069e2e540018b99051a057c2728035126e07e400a846f010e14ec02588490036000405a82a300522e840b380f30b8100a65b6802c8037229c1a78003173213945d0838f0d76057c2378b95006a021c146801503f2012c42480b5000214ec49b801b006223fc30e88f701e600a419f40319242000c151888b15d600b442084e10bad006e5d0838f0d762e541a7800315d61aa400d81f70c3a03cc5d085c080372e5c3ab8a59125e031400d8b99051a057c2728033006a24dc0fc82b5015e06a407585a0805b2e5c062875707d2067c07584a9056900ae046803480532bac4458833174206b4489861d044a26b44d48039079a062c0a94027973e009c5cf817903ee03ba013c83b15d6000c0358013060d00965ce883d04ad006606986e1172a00a4146802b01a600945ce8c9d005200640018026805300b45cc40279c7e2e6c004856f025a2df415d81351bfe0a1c6e280d3172a3cb431c8d2d01b215543978d1b0e6a2e5c69f846113de045c182846d100e238478b8b170126128403e80cf114e09dc17989311ade02a41bc4019805600945ce812d16fa2e545bb802b004a2e74423802b004a2e740968b7d026a1cd401580d3004a2e7464e8e3f00060a1c5cd80091bfe00b417b85551a362e543e78ec71c26225c5cc897d1b6237145cb8d3f1b420f1c0148003173600245ca802d0f9e3b1c0698025173a327471f82871bfe0bdc2aa8d1b173225f470988971b62371469f8da1078e25d47ab8019172a000c5cd8009005a2e641468b9700ba034c0128b9d193a15bc0af802b082a019415d88e1162e229c2b18ac31572009c05589551a9202ec06d81ff056a24c405480eb18ed006676e8a150c62260420386311b62000c6e28b9b00122e644be8b950f9e38fc00c839704d60e7a00cc003173600647dc80d3066604c408f402980523c5c1eb826b1eae0aec0018b9b01a62e541f883331752163401b8c5108963ee4018403781a61dbc50a8bc504cd00a60698b9518ba282c6594025805600dc012802d173100960168b9500062e6c004856f006a02540af8d791e2e18c44be81eb1f7238fc09a8dff050e034c6d882f70f9e15543978ec71a3626bc7968639100e009476e8a3500e223c47ab811f052e25346ff80d508ce19ac63a4025858e00942d88028806f00ac069818f0302170201ac15f051a2f9402d4015811a0052015c8a7048a000c453856315820bdc1438b9b001237fc2aa8b951572009c2b78b9902be02ac01b8ac30292352458b895501b60a340238291019e3c5c3e78ec7026e25d407282890e720c1471f80751c262e740fe8cbd05b201144be80191f7236c47d38dc501a600ac31489e51a7e35746d0871b190a2d540d282e706660d641a58e3f00062e6c0048cbd172a01d47098dff1b8a2e743148d3f172e27bc763804501a62c34158810102fa12d41458c8b010234b417a402b9c7e384c5ce81fd0006)) (q (ReplayFast.packedGroup 5 0x2e6c0048b9f001e000c0008b95003a018402e8059057e18dc003400980ba2e62003c01b095a10f421f8110800b01740078001172a000c5cf8b99005200440168034800700045d1801317320152000c00b173e003c5ca80071736000c02e8b9900020034004843d0caa16e400284ac80130024002c05d17320004009800517450026007805d173200040098ba3000e006c5cd4005803a15fc0214001800a005c0038b9b10820cfc348868d0046266401f80010f6e00f2000c00104d1001e0038b99008d001e5cf801900422e8c025800f001200845d18045002a2e545cf80211746001c02288e1001200740308637003e00ea00ac01d002900860048012803f2e54518804115ae195200bc019002e13340178b9500322e5c4634017805e2e5400c8b97002e2e8c45f4017802e01745cc4017801e2e5400f828d0032015c0af805900c2012c00e80170002014200bc63700a6005a00fc021000a017c01c4013972a04ec0074011801e2e540048b99005600ea007cb95002601545cc8011051a2e7c5ce803117460fe4049882f129e13940af857b043e00945ca80551732057c1468b9d173e007c293800f173500960128b95003e2ddc0264025804e2e545d1857b07f22e7400f80c5172e0aa464a8024804f009c32a84be80632e740248b9e804f2e545cc815f09ca0a341fc80930af610340268a8f016207e44b682b4802700645cf4011973a00c45ca800b005e00445d188bf173e2e7400f804f172e004c0138b97173e2e740048b9b003e016c315401380262e7c5ce801f004a1ebc07340318066034a008cb9f173a00dc010801f009e00c2007cb95173a0a0402780930be615ec12d400d972a0034007801100c6044200acb9502be0a34114801503fa32c2031c001050500b6000802c80530004014401b8002006a012c00100490186000838e80bf0004106402f800200ba02ec0010505016e000812680b300045c94055800207a2029c001012d013e000827e809700041a7404980023272023c001048d01160008a2b1749010e000890280830004110403f80021a0a01ec001042100e600088dc806f0004103403380021e22018c0010d09009e00081928047000452f4021800234aa00fc001078500760008ba0802700043424005864600060008b9f0031000613e800100262e6a000cb9d16c616d40008055003a05b2000c001172a084c5cf8141173a19c400083190b6a007c002883b172a33445e880210b6a07f40b64021804200045ca859b03c900862328363013208ec0688073046a08dc309817b030e05fc066837f013e23aa00fc5b51746007c5b2819a803f2e8c0008319172a) (ReplayFast.packedGroup 0 0x804b000500065cf8019000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800080a000000004001000000000000020084400000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800080a000000004001000000000000020084400000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800080a000000004001000000000000020084400000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 82, 86, 91, 101, 156, 170, 205, 207, 215, 231, 235, 250] 0x40008800080a000000004001000000000000020084400000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
