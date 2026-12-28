import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ee3cc738e3)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x102145) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x122894)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239c53867)) (.fork (leaf 0x16224446889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc157b2f4)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x134838))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc4087f)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b3364)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0x12b826))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239452865)) (.fork (leaf 0x19e27c4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b23544c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c27847)) (.fork (leaf 0x1de2fc588af) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x124898)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xc8589310)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17a2ec568ab)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe35bf24e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea394718a5)) (.fork (leaf 0x15a2744680d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb4561234)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23646b899)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12222408809)) (.fork (leaf 0x1622a452889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625c49883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc4d82302)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043f841) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ba36c4e89b)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b924c)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c234467851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x5d03a)) (.fork (leaf 0x1171a5) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbd5732e4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1b23542c855)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xdb5af24a)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3945686d)) (.fork (leaf 0x10f195) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19226444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1de39c678c7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1c22844f89d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe5dc4250)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15629451883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb255d2b8)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b44682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x114a27)) (.fork (leaf 0x1422644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x11620c05803)) (.fork (leaf 0x10d1a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17a2d44e895)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13a2544681d) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b724c)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1ac3182b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x4e01c)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea394628a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xba56d236)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xba16c2a853)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec5b8b3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe45c124e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x11518d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6565234)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba15426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63d479873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0x13a2644a893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc6d8623e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x20220438841) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17e2dc578a7)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12789e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14224447889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xbf57723a)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b634c6585b)) (.fork (leaf 0xfe1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xde1ac33863)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdc5b1360)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1181ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xce595242)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1422744c821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc638a)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x10ea1b)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb155b2b4)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde19c17827)) (.fork (leaf 0x1622b45288d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de39c6786f)) (.fork (leaf 0x110197) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd159b244)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43584d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ce38c53867)) (.fork (leaf 0x16228448889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11e88c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x102a03) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2bc4f88f)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12689c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3b472865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1101d9)) (.fork (leaf 0xf21d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62744d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd85a9248)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3746a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1540e815)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120890)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x18624c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x101163) (leaf 0xe3dc024e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0xd219c32849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x2023f47c881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a472865)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb5563234)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212423809) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x15222414809)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11f88e)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2022043c841) (leaf 0x13583a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394568a5)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba24c)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x6a054)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x11318f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x11d80a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xd219c32863)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdbdb035e)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622b45588d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x16e2644b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcd593242)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023846c8a1)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5388)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1662ac51883) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb355f2bc)) (leaf 0x17e2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2b44682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b22644b889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd2d9e33a)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc3d802fe)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee35c5b897)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2744681d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb824c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x5702e)) (.fork (leaf 0x1131a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xbc5712e0)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762744d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12581a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be35c6789f)) (.fork (leaf 0x19224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4e891) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x128820)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf21a432849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d2394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b806)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646a899)) (.fork (leaf 0xea1cc32835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1942a845)) (.fork (leaf 0x1622bc5582f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd65a5348)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1151d3)) (.fork (leaf 0xde1ac3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xda1341680d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc758730c)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x1458da))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe24e)) (leaf 0x38c358670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 40 1 4 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43582d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a224447889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc05792f0)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43b875) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e440879)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae34c63897)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xcf597242)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1d239c728e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844e891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe75c738c)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c6584f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1941a825)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de39c678af)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b635469893)) (.fork (leaf 0x1da1b435865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a224446889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e80c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x17a2b44e88d)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2844e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12681c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8d6a236)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ea1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2ac4782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd7da8248)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120810)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e2ec578ab)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe35bf37c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb4d62234)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b22644a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd45a1246)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1322240c809)) (.fork (leaf 0x1722a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16626c49883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11f80e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043e841) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f636c5d89b)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe05b9370)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e234467851)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x6704e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xbdd742e6)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21dc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x20238440861)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xdbdb024a)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1d439863) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1161ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x114195) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121892)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x116a2b)) (.fork (leaf 0x1922a444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1ee39c6b8c7)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe65c5250)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023f4768bd)) (.fork (leaf 0x16629451883) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2444688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2c45682d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722644b889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd259d338)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635469853)) (.fork (leaf 0x1da1b43584d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc357f2fc)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3544e895)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x144858))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b736c)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac3182b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5602c)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x125643274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63746d8cb)) (.fork (leaf 0xea1942a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd9dac248)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4e899) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xe45c1380)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3a472865)) (.fork (leaf 0x11718d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6d66234)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235464859)) (.fork (leaf 0xea1cc32855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda19426845)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2744d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd5da4346)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xde1ac3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x13a2340e80d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758723e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x20220430841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c578a7)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe25bd24e)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x79072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xbfd782ee)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c440871)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744d895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61dc39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1422741081d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xced96242)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc6d8d3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844e891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe75c7250)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c4784f)) (.fork (leaf 0x1ce19c31847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x110a1f)) (.fork (leaf 0x1141a1) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e639471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb1d5c2b6)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2c45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de39c5786f)) (.fork (leaf 0x13225c4a889) (leaf 0x140850))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de33c5788f)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744a88d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdedb624c)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1b43582b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39462865)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfa1d432855) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd8daa248)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3544a855)) (.fork (leaf 0xde19c2782f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2744c895) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xc9d8c240)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe3dc037e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023f470881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10f18d) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb5d64234)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439855) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1b22844c889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd55a3246)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x19222424809)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc658523e)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220438861) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3945a8a5)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe0dba372)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x72064)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12223c46889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11d88a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xda1ac32863)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b124a)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2b4558a5) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1131ed)) (.fork (leaf 0x1ae2644b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x202384688a1)) (.fork (leaf 0x13623445883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844e899) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe6dc6250)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ce1dc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c62ac51883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da394718c5)) (.fork (leaf 0x15a2744888d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11a804)) (leaf 0x1ee2e45b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x123816)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625449883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc4581300)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17a2ec4e89b)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x148689288))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdfdb836e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x5b036)) (.fork (leaf 0x1161a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125e44274))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xbcd722e2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x1338b6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12589a)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c437851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcbd9031e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844f89d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1288a0)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb7d68236)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc5388f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc718d3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x124818)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc7d8830e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622bc568ab)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4781f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe37a)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x14224446889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xc0d7a2f2)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023f44087d)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744d895) (leaf 0x145683286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2b45588d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x122814)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227448821) (leaf 0x148860))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe7dc8250)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x216437d85a50aad0bf651786f513ca1c7a16cc85702f10b4651982cf15420b52167c2d914650b3637a8a3a85930634261412f825e189c51b42c7878e0f340fa8a3a858b121c51d42c3946e0fc41fc8055082a05ea154c9c513550a861a9834f02f50a7e0ca8a2c853b00244fe897f13be284a14dc81f15e2208a14cca3b13622bec4d642979212242c0bc42958baa28a2145c88705150a4e186830f02ed0a460a8886f0517222c0be42898bb228a2142ca2d0d6e2b6c3584101878e0f8451b89d704fd03fe07f810102f509fe3e28959126109f641c883d02f109de241826986160c240bb4267879a241c51b4265870a28a20a8ca3510d60544437426385fe0bf40bb426185be0b940bd425f9d423ac20e1c1c31a45096e0e18d2084b3070c68f42578386347212ac1c31a3506760ce8c3a849f067461c4243833a30da11fc19d186908f60ce8c3283430684616423b834230aa11cc1a1185108de0d08c26846b068461241a38346303a119c1a3181908b60d18c0a8457068c60442258346301a111c00b17fd08860ea8ba8843f07545d3421d83aa2e9210dc1d5174508660dc8b86837f06fc5bb4217837e2dd20e0c1c116d1075e0e08b66834b2d640eb81a5169508560eb8b468427288413f420184fa1f1c51b41fd938a15ac38541f593c61f644a341f39082212c1d3836e83df0df41b841ed945a1adc56386b483d328a401e80c683cf0c140bb41e5945a11940f1c6390d69078635d861f0d2d077e0c085631086155a0eecd351a6e076e3ed82911465070e68b80011a3106f60c88a2c804703cc01180f8804f0ae401382c0837728ac34b8ac30d2906de5bf8b8100ff15b403f8a348347300c0c18c0483433084611819f8c8a28ba0cecc2f030e30c206acbef17da2f0c53d8bc4819b03545ec400b80162fa45ec80dd0016072c0ea8be9019a2e645d48bbb001607540dc8be9019a2fac5e88bd317862f145db8ba703b62e5a06ecbad14f22eba066cbd9171e29b45c8400b83ba03340ea8bab03962e740e18b8d037e2df406e819f0342068c0db819d00163abc7568b0c8017002c58d419d833a2ca20dbc1bb1665068e0db8b408343068c5a8419f833e2d8206ec1bd16dd03360ea81cb037206fc0e08bbf17822eb45d78ba917322e6c5c78b8916ee2da406e81a503422d245a58b451672033459b40dd96b203745a941dd83aa072c0dc8bd517ae2f0c5e281d917762ea45cd81db970e2dfc5338b8083b32f145e18bad14e62eba0ebc1d7166a05fc59b41d783422ce20eacb9f030a2e820e5c1b903862e2a0dcc1cb03aa06e40d281a116b62d745aa8b4916962d1459c80c9166d07560e08b6a839706fc5bc41c3838607040de8b6c838706fc5bd41c196c6000c5b241bf96e206045b941bd833e06e45af419f8346067c5a741a3836e068c59f41b7837606dc59841bb837606f47568eab161506f60058b188377067459341b9833e06945a6419f8346067c59e41a3836e068c59741b7836e06e47558ea9161106e60058b16836f067459241a5833e068459d419f8346067c59641a3834606947548ea7160d06960058b148347067459141a1833e2cac0d081a31d4a3a8c58141a380162c420d0c19d163d067e0cf81a11d4e3a9458241a180162c4a0cfcb21033b289458e400b94422c3a004c0091582002a0c7c009157e002a0c6c009157a002a0c5c0091576002a0c4c0091566002a003c009152e002a002c00514ae001a0c3c00514aa001a0c2c00514a6001a001c00514a2001a000c001149e000a0c1c001149a000a0c0c0011496000a0bfc0011492000a0beca271446290a0bdca25144229020bcca23144e28fa0bbca21144a28f20baca09001505ce4c8800a82e3263c005416f931a002a0b1c98b0015056647b800a82af1fbc00341558fda001a0a9c7eb000d05463f48006829f1f9c003414d8fca001a0a5c7e3000d05263f08006828f1edc00141458f62000a0a1c7af000505063d68002827f1e9c005413d8cb2001a09dc657000d04e632a8006826f194400341358c9e001a099c64d000d04b632580068257184400141278c1a000a091c599000d04862cb80068237165400341198b22001a08bc58f000d04362c58006820b162400341038a9e000a078c54d000503be2a4800681db151c00340eb8a8a001a074c543000d039e2a0800681cb14fc00340df8a76001a06dc539000d036629b800681af141400140d18a02000a066c4f70005032627a80028187001c2798004816f001c2788004814b001c27780048143001c27680048137001c2758004812b001c27480048127000c27380008123000c2728000811f000c2718000811b000c27080008117000c26f80008113000c26e800080ef002426d800a80d7002426c800a80d30a840024067853e0012032c2990009018e14a800480c30a4c002405f84d2000202ec2630001016e12f800080b3096c004405784aa002202ac13f000900fe09e8004807704dc0024039822e000201bc091000900ce0468004805b0224002402b80ca0002014c0630009009e02f8004804b015c002402380aa0012010c0270001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x283216dc2db146515661698a328aab26b451d4553936228ea2a8c0091425153e4d48a3a8a6b24b451b44cf936628ea242c9af147508b64d58a3a843b121451d41c18302155a06ec009099d027e116809f17ee2fbc5f680dd013e2fdc06a8bed17de2fe42f98bd917ba2f240e08bad0b5a2eba06ec1071451027e29a821d17b203742a78535013e07045e58bb1043614240db821703ae147410a8b4314b62d122a7c53514522f145e4809f038103765e18bc901ba070204fcbad013e2eba2a6c76715c61daa2a4c77b092d151e51d89e50dea138a2a2c0b3015e05da2a1ca290ef215ac14a454194060dba29fcc730d8631d2192c2ef05420c9229ec3cb02ed078e51686bb03c514ee44a889d148d14e621a8a388a3b14745ab421d843a2f821c8c3911ce914de1c88e728a6b08745f141b7836e2e0a284c509172514ce6c382e71b1114c66608735198514be6e5888d1b99141e67e81d119f5119644b8a4687871c7c517435186de29c41bb40c59452031c53780c4869b1ddc3b342d788ca261451942538582296415e41e984ca28a405481e884471174216421f946a0a8410cca3505de0df419141d9816a089a0ccc1991459075651b89c5139228d413c83f083a728dc13c84ab07e1033e4448885148d032e51480cf14b2032a0e8c2530f2e28b20e5c1d303a205da0dcc3c31475068e51686430975068616b8a32833b28dc1e3843f07e104be0bf850681fb04bc51540d3908620fc0bc40cd81ee29ac07e40bd86a20d34522400b8a5e14c40ce81a1037e307c0d1821f0432002c0dc81cb03aa2ffc5f68c01175a07640668baf175a2fbc5f68b7f170202f42dd8a28819b2e1c5cd80cd175a2fb40698b8e819b2ea45cb8ba7177a2f440668be4843308645db822301aa2f3210fc22301aa087c5e88be700163002298c513189114be62d8c4a8467144c62341bf846614bc10e8be7037e087c5e9452f97fa08745f08bd917f62fbc53e8bec843b06fc5e78bcd03b207060d28bb2837f069410c8bb8834b08742978531037e070428e81a48a6306dc5c2452f8a122e5228ecb5300a22d5228dcd09000e342a28ccd43000a351228bcdf7076637d224fca2b093e28dc72289711c8d127e72284431c8d0e461c88e71094639ba1c8ca37072239c424f8e6e87230e4451d45159d22063c74942219d32002474d421f84322ef4110850903962e6210cc21f0a2a06dc10c45158a122e5a0dbcb7f036e28a403e8b808a2728ac61e8669187d01d603c8075146a2334514421199820844661435794760d5c16c89a88a132e3c0438b908a0b2fb45f785ff0bf205f217eca2f0c861e3417e450380e601b20caca3505e209b419141918a1a174201dca2d032200ec0ca450182fa13fe0c2817a89fb0a1c13544fb9476210426c44f98a1e1a6227bc6390d6513d624f8995091913ce00084f289df20a427744f384de09aa278c5650e1511d6514838706fa11d414a44ef905e05f2276c59d0a1a141a275ca3712662bbc49a44e990d228d2273c2ed05d205ea272cdcb1b9a10f444f8a3489c728ec4d48af71361079e18081e689c328e422d8436893f127c26fc4a3146d12262448a3a89bb1a4c51544a39386128c51d44db8bda05f226bc0b507520dca034c2c1004e28dc1fc83f100d2135a26cc9bf11f626ca26bc05502f5135605a837289a710ec2228a4480a7175c514405180a601445164415882a105c0bd44d187be0f740bb44cd946a21bc5778870899721ac51a44c9925e28da263c5fb0bfa291a261c95b12ae25544ac817d0bea17dc52344c19c5a257471744bf913622840be44bd8d96291a221c443147112ee3568a2c8973236c4728a4680a7014c2978a3284cf099c21744a98c02180c52344a78ac21742252c6d70dba291a031ca2d14660fac231829f05a60644031803b02f50b6642c82d8892f199437e876688f71dec23d43919cde39c41c889c71469124639c8737148d121e3c786f50ed511f63bd876688f7197c2cf879306b911e6255831a88ef257c4b28a4688eb159c51a42d585aa28ca239cc79191d1146320845088e3197c3b7446f90e628d2236c987088d11ae51c83d308ba1102233c559061911464f28297089f252c578894e889b1994224c61b0c25111e51c842d156e10c20f2c46303c911062168a38831739640c58e5a887b372c1aa8dcc884f38b4717896912d605f220fc9ad15da26ca20ec37315520dba206cda51b6d102e6ff81891c010fa673d83e8880f0c0c1b7440587a6120a1ffc729145d0ff61e3848487f71f540a2894c87df1f3c0be43ed8b56280c3b543eb9466118c16a418d831a3a121f4c18d1d050f864ab8955148d0f6e2d085d287b3277c4ec8a468787123454a8482877b28a43bd859f0ba50eee4f2863b128d0ee64ff89df0f32284a09bca2b0d2604dc348436586ca28ba1dbc59b0aad0ed6310817c874b1b9c309439f894212221b1c9ef06c50e6632f878b0d7a1ad214fca2d08c60a7a1cbce2d083238ba1c8ce6f095a39c21c7c891148d063673f818d1d010e36321894686ff1bfc37e817886cf0a5c4d4436593ca0d8e321871e86bb1da4576876e86af1bec37c8178869728a43bd859f0ba10d265568370867f16942e8419b833628b219dc6ad15be1aba18ac12102f90c4e515869115be1a3a148c29114690c3e14b81f4861b)) (q (ReplayFast.packedGroup 6 0x1a562358a2c8d27199c33281788d231a1434384c88b93048409185c88d1f0aec54d82be895b151425644498cca1122346ca290ace17ac14a468b8b6a28a446685670bd61dec14a46898ae6054c264468391fa23fc0bc468182c228ac3bb86690edd19f621f86588cb70ffc56e85ce835b23f432d41a7834e06b4150467b92b219ce4ad817c8ce30584515866908f9198e03f8a28843f28d451b827907e20fe402a821e89471284251822c8cb71f042ae4659885e2a342bc453d879214f232bc26d04d51956146826a8ca728ec25081cf0911194651a84a100e60c6a327c78f145d1936138826a8c0f02d4256c3a706f1128e25184ad146d181647d8267087e28da01ac03502ca1612301c903120a05e2300c8cf072a28d22f1cdd51bae10f46df8da91b5d178632f87770ed9147633685b90ec9146e21f8a3907821382219c43f086514666d68dbc8a2b362c6cf45139ac235da283c5070a3114066638cda874b0e9465944c5993a32ca24fcc9d197108f611e8c8e84ab3144635423798a2319210bc1dd0c0e36320eec1dd0a3635e20eec1dd042e08dc12a8d2c83bb07746b14217893e085c3028cf2893f119c3018cdc88cf11443008cc888a30e942f18cb4874b0e942f08c9e874b08f428e8c90847b08942898c7a844b089411e8c66844b08d41128c52869b05840b3834d145500be0bf804b005d0bb6176882d106a0ba428041838cd623fc0c1863f0c3a0e92226c08f011611421c8c1810aea119a140c183120a1bf42264233898a0a020d2c1a50465075e0d28bdd03ae14545fa4235834a08d424f8bde8317062c1c845178a2e0e42305c18b0c15192e28b860a8c9338a471c46479c5638da322ce291c6d18ce7088e1c8c63379c12c462f9b8e376a316cdc91bb118ae6e38dd88c5336946dc46279b06365a30bcd851b2d184e6c28d988c23090c6b641c399ce070a307cce90385093e65f8cd28477325c654400b8016321a119cbdd0469069611981a5176908ce5d88bca84433a1c11042159d0e3a3204fc09f18dd002e04f800b18e106fe10a8c54813f183c119824f0476027c0df8c1c8c1f085462c460d842a315a110ce8b0441063673e818c872339b41c8460b9cd60e4229bce690a6d182673385368317390c0c545179c82062a284ce3f0a11096e71e825a84b337cc12c42579be2095a205cdef0816145c6fc440b8816380a303cd750a3707746af42439a66090a11fcd31047d08e669782388a3334ac11b41dd84aa146c28c8d2903ba34e228cc5191a8d146e6a88d52838733e40e1422b99ee08aa10dccf50435141e678821684ab181412a851b19de141c67f451b8a363432302ccd90c073314300ccb10bc7326c2f0cc8d0a3b31dc289cc63047b0894627423597e6075a112c5150a2608f411a8c1517e20892289c513188114565ed849f97622f1a0dbcb45036d097e5a181b68443097c11085151d2d08861108e9e84bf097c24f85151d29127e1108e9c8317062c72b849f1c99062e0c58e608a13142472a849f1c9514260c58e5e84b7096c729849f1c91096e0c58e5c84b3096428b8dfc84b3102c703425784ae145c6fd425788163812121c24304ae07746a042578a32353a121cd511ab508fe11f824303ba34fa121c5191a9908fe6a88d58847308e411f81dd1a7908fe28c8d4a847335446ab4237846e08e40ee8d3a847314646a442379aa235520e1c1c3046e141c68342378a363452115c25b0456141c682422b8a36344a10dc2590436141c681421b8a36344210bc257042e141c68042178a36343a10ac2150486027c60c8238842b144c62241d783ae08fc11b822b182d075e2898c42836f086c28481b7042e075c10a851c8a23144401e8a28879b0f344808a368bbf393c16b8e5089cb37b41c38dea897b222444284bd051509de51d84b704ed11966e58dcd09ca11922aec0010fe61f543dd4557830215742ab44f7945a1aec27b4503860e0e9c1b7406d830201c403644fd800213f2276c38508e9136651586bf09f107564e081d4898f05fc276444983061122261c4d91475129e4aa8957098e130a1dcca290b46129a1dbc181076d0b1e1e082c6861b0604186400980120ee20f0c1e1145510b62168a3885eb02b40c0808505ea071c28145dd8b6e1ba40ef45d39452174c565828887330e6451645d98d6228b22ebc6b71459122e2458a3a8907120c51d448d891a28ea2eac727145d17463918a2e8b9f1c9451745cb8e4228ba2e4c0070f51171e3598a2c8b8b1ad451645c38d3228aa18dc31b1469170600087ba8b7f24c451b45bd800a1fc22d9c81b146516762e88a288b37173c51445998ba628a22cbc871146916564368a34853b239414e426b800209aa2c9c86f1469152e001854a8b23062447c429b853628ca2c7c825146516364118a328b17207451943f187e228da08ec18302390c6618c8a34863b0c7451a431f863e28d2191c32314690efe0c483be86430c8451a4589830e196a2c3c18100d9031e0638a288b0b05fc0174197832e28b2151c00505450fe61fc8a3687eb0fd451b43f387e628da1fbc3f7146d064e0c98a2c886b10d451c442f885e28e2219c433147110c62188a388b07060c309425d800e09722bcc437147115de4998a368ae724d451b45718d1e28aa2b7c697145515b63488a2a8ac724dc51b418f831e) (q (ReplayFast.packedGroup 6 0x173c56c85d0914716942af86e3114522ae5178cad0a6232dc66547b994522f143dc47b58f6a28d2453c4a1091d229651686bb0c6e17121b1c363145d2146426885102f1228e428857f0381227e6688cad196d227651981a1153e0b52326c28705e2193244bc0b10b090f561ea8654912b14ac330c66111231434097488d8f4a12fc0be48898cc2131a440c0ad10fd1d0e6608743198521fe042858690fb025c04c817690f71fec70c487988c606f236cc6d9023921de54c831e90eb159c0be487388c610ca438c5b90b6e05e2437c0f314de03d2436c5b910a50d161a38a9f068921ae51a832314ca0c7223ec69308f9214e046808910a521a602783ea8b7f16fc51b485d92a22b6c4a54821945a2084014ca33145a011c23182d500520a7a42dca37137e23ec2df46638ef215ac2ce407d80fa198a42ac2d5059e0b5c0ed894690a71ddc34987668b7f16fc56a856290971bd44f289b4908b000c1ad817a9067098416d4831946e09e4034482f8fae1702412c9c11369208e3c681bc832f28b40cb8a5f0331208602780628fbb07443ee86ac83eb260c0fa451d8f1a147240fc8fb13c626d240ec54d0ed607440cd45e18f1a178240dc31f064601cc1368176805b03dc01680f2902f35c46c88d5d0a25204e4f2854e89b717ac26d480b84f228da0fdc279087e0ae201fc1f7007e07ea403c27305812006515843f146e18944b8856c8f8f25c421843fd9476126c1fe41d3946e10fc0e94367947627941b3465394761f1c1ef865309a11f1e51d84a1091612340e682628ca7098c32947b98f7208d218cca350f8e0c623f0ca3500f61f8425587c7954e0c6a39cca3505e6128418d4631830e05f2308c09d016a28a42d6876e8afb28d42be85948c1b16ac501854c84bf097c39c451784be145a272c4e50c61096e12f825a8817139420545df8bbe1832283c7590a0d08e63ac8238847f1d6411f41dd8eb218420dfc5df037d027e2ef809e836f177c3ac81b703b90e962ef81b7074911462ef81b708a1085e0db85df0eb2085c6cf4467836e177c2338cda844b177c0db8224846b177c0db823481ab177c0db80d48477002c11d464b84be192a0c5c25f0315182e12f860a8a13097c28446338f8e18ca12bc4e504ad09662728de904b11ff63e38e0c8ff71f1c707415f8b46169c0bc415b82b6057c0bb47eb82d205ac0bb47459456136428786bf0fd51d0e3a2874302f91fe60be867b0f9e25323fbc98508811fc6423884902f11fbe4f287ab937e1eaa3f6ca2b0b861fae56a84dc8fd3064c546819a85db361c1768d888fcf1bcc51747e59472118c0b284408f6b23343da47e39982083c66147e1946a01ec25583188fbf28ec37a89e70a9d1f7637a8a2e8fb728bc4f286430ba917ce5f785f317d91e8e51a8dab087a1e8a0ffc0fd0c4a07fa243c6f5090e1e3c5708764862f28ac28687830ad908f60db85df044a11cc11e853f18c10b8e2178ab908610b8617082e31489080646f88c480ff080418b807f09951f4e2998d8e8f9b172c57283c2834b1e3c37981a48f930e141a4c34906e51eee3bd807b1451002e2ef8c4b0f76002a3e3ca391c120f3470545df982203f4609425f8bbe28e20dbca2b036e144412f47c3872a28a23ddc1bf013d1ee65f7810717d9053e0a7894e8f6f0e041bc47218e4228ba2f8cac90b3117be2f785f1148d1ed62b584ca8afb2b2c23743b78afa0eda3d9c7d912a5110e2218a36872b0e5446b8a348f6303b4074859a86770cec516414f829e251a3d7c3a306a11eb651686bb0c6e07b23d5c8fb0aa91ea635d817c8f4f38cc71a83971c42388a0d9cc73036631d23d2ccc10e76330a3d1cdaf03af36fc6e841a58afa0f0a06ac1a501aa075a3d0cd8f0f3f35946bd479d98e61b4c63a41fd8f0607f22c8cdcb06c2373225ec4bd0b22291a3cbca2d0c72253c09d85c48f03385c711473d8fa205f2399ca2d0346190c39946c99932328209cca2d145e18dc2ea81390b8912fe660873d1985048e6e584bf1b99046609181190b2510462e7813307850936123824d082107160e281c702ed104e63986c918e9104620984108c2b18542c1473381be1712396c72d0e651ade517872f0d6d1dfe2c181788efb05f414587cd11051dce3348a2a8ebf092c07947338e66291a3aecdc31ba91d66692827b1a4d1d2e0c081768e93116c2bc47478ada039c2b747419c4a38ca39cc64b0a120634304821507d2088239ac6250ae110462088a448e531cc40be47278cba19840bc4725994232da391c6db0ae1196632c8a388e431cc42bd85ce8e3f157c0e04719945e18dc39785d48e2f04f409a85d48e1f28ec0e4870d8942087236ec6dd14711c16514856b0f061672380ca3902c2110236ec1610d6b118c22040f9816a092c07c44df8ef61ad2257c4af09bd1b660cf89468daf03b407485988d9f20cc4188a4688eb28dc515862512e215ca132c265070a17ac23a46cd8eee11c2365c0a3014e05da363c7770d261dc2362c2d7086109ee100827b14690f8646488d107c11af616b84630b651ae63e1855c8d6f18ec2ea46b58cbe1dc2359c16902d6079a358c7c50a691abe1e686a08d5b1d94570876a8d5328b44c181a28d4719b433581788d431964516869f8cde10ba34eca29094e19ec34dc50f0ba51a663df87c90b811a5e1d3809d06f1) (ReplayFast.packedGroup 6 0xea41b74a0586e229dc1bb49fd875202d41b749f78c72256c4c747298e5e1ca24fac395057127ce2a2836e842f0e9c20341b793b224f44cf81b70a2a276c10b49ed947606e40e68268800f001c52249e1937e01ec51a4207840e2912491ca3b1382248a4efc48515fe1a321d6c3ad01b9249e51d8841124d276e6b888c71ae5227e5178e7713e239e2434ccbd113d06a64348a32834f069c0d480bc841f02ac1d4841c8417083c105817a8c67072431949d99912322c37bc6f7145d0ff651d82f907f9275637b863289d328d41a8837714520e1c27443f587f22a0c1fa49b3870a26ca4e7c87b1c4927263f987f502f11f8605b80a10cf625a451b843f0fc1271e51b89590ac5067651b8279033914062808506938728dc13c89c28a23144451549c389360fe222ac2e1148a115416d48958b521fd444a49bd946e25642df414b8296055442e47e1893609e41e383f882af05340ab885c87270e4c3f049b3875202741ba49b1889610c24d4ca33075e013c4d449af94720f1c33e49ad82f221442e049ab86220dba4d4ca3308c615623dcc3cb0a8908d64cf82350f71267e5d680ab175d265e0a4815310b926561698d7e89d315ac27446e78dce1ba40bc45f3878e18ca102c261040a0b8211ac23501aa17cc5ec49938b02220a4c8ca39087e0f1c2bc498f929a2bcc4a742eb82ba0594149410f821e0bac1df47e1946a09e43f0485586f62152318c35b113618c24c6c7790a9922d6375854c89cf361c2738d888eb3086c6658cde8e6f361c2ad8d8886871cdc2c4434186822a9c1a14037863600dc191421b8eb2086a283c7590a0d08ae3ac822a8c1f1d6430741c38eb2070a0dbc759036d085e3ac82168b43168445a46318c6205ea4c5c43f1471262605980490b0904f6344813d02f9261e1be82ef06f1261651d89c5107615524bec463088d0aa651d88410551240651d8a03109e153a185c1cf0616021403643f7946e04a420b83f68d93333c44f85310d910f361e68a388a4728b4291890092f3112c21f84ea8db731cc36d8c7492ef361c41a8d8892eb197c5154973889610fc29a48d58e8e23542b749478fea14ac2d946cd928e2bf44a445e18dbe1e342f08ad30d9910062008e208baf175c2e2805105ae15622ecc5230d7e176243ac87514692596002817c80ab01541fc495f8af628ba498ca0306fe207a43ac8750521197651a8887126118f6045808f0cba186c31e877e8ddf280c42541a194660b6c53081a08ddb1bb437781789283187c39786bb0b11160e32085828d1b0c1c2a741b1945206c4561868c8bf717d42fd84268eb333b41208cea813f1d6404f893f18d1027e04f8c80927f31cc63a8c611522317a49ecd9d060e366a3bfc6030efd132657e84c88d6328dc4eb87310e5e19ec358817c83f3256c51a867b0ace0a420fbc4af137e0c7a02cc1f700b207e249dc2d708b6253a3a4ca3b04c61c322d8c3d30e9116be2d785b102f124e6519804f0752156249bc56103810ece1d988df06ed008e1d38022804f0df413c80268ffb0bbc1d187fc926b0e1c2c9492f93e212dc4a347fb945a14b43fd488f9456143c497438f911e0e3a499ca2b0d7618842b749318f8a15f2497c0df0fd914a629485270ab1232e294852705a921561c18a448ffb0df41bb41b1836228a23fdca2d0f36068a0d8c5670bd6014a0d4c1a903620a823e5ccc10416330a3c3ca35064229a419147658f1e1d92319ca3b093a122a127c24f195a32ea08bc599022e1672267c22f0392089a12cca3b045a2bac267423984b218ca10dc21b04711d6604f8c8284af1fec70d424384ae373c6f0423f847e1d641218d6e881708fc6b542d3847e35a212bc40b0ff902ee6f28256817302e405d4241945609043c38a2885a30b4442a4063889e28cc4a7894b130e076c16940298052018a326c7cb11950fee0bb853d0c9905160a287d507f62b744a8487390e628e23eec24b0fb91eae3d58a3a8fdf1fbc51d46b991fa1ae2496c65f0cd21a5223ac43f08e91a863508a3892571b7c5174889947626fc47d89aa886710cc51c467d8cfa28e221bc2d7086d09fe13f8a368fd31494444455b905a139c41a863084e30f24178827109f913ce3f48a2c878b1b8c2ad8575038106960d28a2e851b0f14180828d09e506b641f81ac8a37146c51c421384f6084a12ac5df04a90c362bf830c8f9b1f34517492993c6133a493c9c5090924964f3848492471bac1164921815a161a48fca3b09a2087248ec61b1455246e268826a923316ac3c686f509bd245621f842e9227378c12b4911809a1612486c2310452291205dc0bb02ed241e28882b88c3b18742c1490592b21f444a54903829e05f2480c6bf0b8d23e607580db0bad0f461e783d102ed23de1d483788b5b02b40588176815702ac2d68a2889cb139431948f59aba3592479c7f30fea235a475cdd111d31ff46ef840a91cf1dec46848e591ae1d92252cc73094a31d2471cc73036a31d2470c2e10a220af246dc3391b75236651482951586014a3d4c6bf0f51235e37986f102f1235609d817c91a72fbc0858bec91a31da45748766919f1e3c3b448cb8d061efc2e048c79b0e2a946c448c38cbe1e343b648bd809e28b2245ca3b043a2abc2454879945a058443c47758f121dd43b548b591ce17e646688c4820f041c2fc8a289163)))) (q (q (ReplayFast.packedGroup 6 0x48a56dca331ae614cc54343d583ce0f52568c6f50aa9253e03781768e2f28ec3728984829f253c0a7871702f92b3e14b86ee959b1de42d58aac87ff28bc3c686df07fd13fe27f8bee8177374405d4acb85e61c3a3d2c7a50a092b2604e88f6951f28b43c98a8e958f102c6bf4ac39ba602ea1ffca2f0c6e1cbc1ff4ac187be134455ac26910fd11be268846e8a4b2ad451641a3945a1e34336852503452afe2a288f684bf08e412f4abd8cf61a0c4a74a918ace2a4255dc9bf153d12a65f784a917d92ae625789bf09152ade0e4839e956b1a8c0bc852b0f1a068a417c7c1105d2ace36f87290e152ac60dc89f1145e190c3664a09895e26fc10e422193c628220c6c18d04412abe3218a3e944f289c3fc460d8dd61de43064aad8dbe2aae3c6876e95531f44366425f8176097a3b2c5ad0ec90e7e179839e8e33158426543d587aa29b213bc4b713da09da1ffc3ff159a1c62455c8ab04352a9e06a8236954b364c5064aa385f225de1be8a048e8729dc50789770a261d0c2804aa1861611ba54fc8fb0ddd28fe4f787d90d9916262c4817c90eb37146ea4205993232b42334203840a080c17047b1814a025443a42118b4628fa103ccc11986084410344078746101a326c6230b1118f604986f90c79183e04680910c9908fe307823e8387070c11f41dd8c1e077210ac1c303b906360c682148c531ec43144a9d8f6236d2506c7b11b65027e04f8a0c845733941154a0b98fe282a4f8c9f1145d115622a8a329263213c49845d783da175a370c5ab06061b8254cc5ab0dc1281e0558a069207240c51d4a5194a228a2512c8fd1449083e2d5820e93bf277c51d45b18b6228e24a3c947146528564be8a3887c70f341f1409991fe0262200c4011c41224e2af8a148617025c18544498de223fc320844886c728bc379857f0f1a0d8a283c8931c5d03de24e821c810303fc07b406f810201ba233c4670a0d1f3651789ef0f1a1f3254bc78d0dbe1dc24b3c28b0cf6259c0be41ef85f207ba3dec7bd0b2d198e3318a28952700b413043d1893a0f4410e413b8276252212fce21146e384c260825e9523222c2cb447388e6127a547c5250975259e3e887c50b791f3632187cc83af075c05d400792ce001c2324a0f9b22283a545c59f0f1e18c2544c3030a6d284e177837d06e904465f7811117d91d9612582268b5f16bc3b244ff97da04560898114884738b47178427084a108c27f47f98186028405b87f88dc302ac1d3836e81331b8404c441388260bb2463cd871b1225dc50940e581ca1672162c4b10589205e50788c7102d2a1e6bd8a76950b091c0e2822682130424522435986b20d7c52246338c6628ea50eca3b096e2872541c18702f52a062a2821694ff338c1154a7d874e02d40f3836e864b01e419244018802100c1fa46318dbe1de43b5436186c218c253dcc7d141529e624a848e94ef363c50745578aea155a53ac1cd039e05da539c3030f5d077e37181de94e30b7c1514a6f8de60eda536c3a70a8a0dba535c72f0b1129a62398ca294cf11cc2624a659b9637342c886308a6f0e9c05a836e87d314dc1f445158a261cdc28a48a19ace35ea318c8a10c61298e6c78a0f1b5d1f4e3e98a0e8f2f1ccc3cb4a618cf62532446c20b000a223252fc0050a09086e66f821a80df01bc2c34115822a291252ec28704d5240e258849509111e863d08a0e8f2f1e5c4814741815e0214079425f8c8a21ec3a0825e94b7108c212817a8f5b28b43c687ac94b302743e445d98bb228b204cc6410c3900d60248099006924f62d781790a4e04ba237c93d02ed05362898514829305340a4846e94af1b84371817892d31f444b44a558dca28ba2cdc0eb0b35230e37a88c294a70dc455688ee8d9f361c3678d8894a3143c2f685d2949f05440be4a4d86060e1434b4907920e16721fac3f5146d25a64b489488b8728ac35d861f0b85292e26d85d2947f1bcc51f498f8c7225ac4c74a499456256c310898f025a06ea4fac56713e9137651586bf0a1e1372521c9690b79289e56e8a2681cb039414a439d873a0dec1b947a19ae628cc6ae85330f410dc61ca88cd06e12906466859c947f15fc49b4a3d8516159c2664a078b56281a518c10302f123be1ca88cd06e50d6e6e5835b1b991f4e6b98a331ace35ec3e9455191de1542513c0a1016e288225cc4b9118921166e58dcd0b22211409143b78ac20eda4e3ca370f8a271a512c7c10faa1702511c65d10e9082e660820b1985288633d8951089e1f3c50fc63b02f9287618181b8943718ec227470d94760be43864185830a05f250cc2ef03dd27d62e9851113ea0a52020c151023205f2018c0310081259e6e583591b99258e06d859a9127258c4b38a468e5b224c3964a178a5612ea50ac6e3076d1ed63e087b4942720b40be4a118e6605f24ecc39d06f1267e398872f0e5a20ac0be493d84d213f2304c60907d1227e22f82e089ab0e9c26a423d93b2267c11e425f913e097a28ac93d0a2918a649e8628881b24f420643a5933e27641d24451933e27642284467933e27642334225933e089206ac99f01a911ce4ec84728477276411d400b93b2002c64b8caa831b227c0c643e9913e0fa2507c93d1b4128364ec8c949417276464947b1927a368a1cdc855148a0e6c1bb458b8f62162a504c7d912a101060208584940f) (q (ReplayFast.packedGroup 6 0xe40518a290616020418189030ef629441a583cd07ba0f7c51b878f07460994231876902c202e43e3837904260dec2578489096a10c426982450452089a1a5c039014628a41858463161e28a43bd8701119e28ba185c0ab0b56101a132ca290b3e1dec345826506ed0bae2b088d8851f0aac0d440a381460f741ef828e8147016c1d18303070a0de452e80a316190a3e1d183031615004e0088013051d018616f82e500c10b7653a8748858b094406e42a593d21542147c3df161902060e4808084ff00b401442338f3a1b6c0be42038eee18942b741ff946e18844ad84ea832715a438540618412080a02fc28305b5015e47e882e8073118c02b8a3b15da00e4183819300be0c14352844700c228da0c9c03908c61f94220815d03cd01863f78a2e8073015c51d8aed13fe27e4501846300c228a43bd8a0703260f341d48a0506de0e5405780b30a7a28dc49e885b0f8200e433486930f8e0ee433c84ea8073016c1d4836f016602bc29e8a371476216c01c83d707a900e65148a05072a013c503877b08c618440e881ff050e27cc3528a2f0072208a0ffca3b135207fc514885f0b3a14342268a2e83ff1fbc517419380ae28ec231844102ba280c02d8a5d13e5018602b8a3b14061eba02bc30300ae0f1c51b83d307ba0f341528a03117622bc45f8ad3140227ec02d846300c2015c1ef83dd07462c2a030ca290ef624f40308ad50f8e25b433486a515d2064c0d687c10b81064e0b783a3030228a451b877b127a06c45178a370892064c0bc4061878e0f7c1ee83cd00b6118c1d18061009e151455f837b02de10c415b802f09a229d43a08903049209442694193945228dc28684c7077a14a42f781db13ba272c4a5827f143d05be1ee83df157e0e0c2a2804f074628a43bd816508521a9453a8ac10e82240c03e824904a223842ce4061946e13ac30d862114521dec52881b1042605f4577860f145e29bc34981790a1a131c1a588cb0a52218c17381db0b79015e15288bb115e22fc5698a0113f6280c2318b0f051e15e4220815d05d60b74514877b135e111451b823306162c340c083a3145e0f8c1d18a3708c62c3c514877b05d606c43c786350c9e06e43868ab9058a27c425a82130d0614343f484c7077a01841a587ed0ada014446587c5029201f417082030afa06bc0ff889900ae17bc0c9816f07690f8e0278abf0e820dec0e8824904a218d416284d2876b067c366430b88c61104175805b14b90b76231844105ba0c2c58642dd85d6016c52e42a580b60c0c20380af0166134452e8b0c851f112c2bc423394522ba2030ca290b3e1dec09b8060842728dc33d8573138e0ed2032c31702f10186514877b1495016e032805b1366118c1d7804f00c2019402e805b1476280c5768433146e1ff4152821305ba08cc14783e507c6057421882b106ee0c1c3f78a2e93670f342a38a2e88670f2c50a843313e521c651d86eb14060aa2152c2a7054a10c458a83768b5f28ec37589c5090910ce0b281e680cb118c58785af08c628bc02d8b11160628dc51d85470dea242448583af009e018436e893914520274219826f10e21f7435687410f1a0192219ca3708c609bc21989b3162b0c1435249398ef624e22d7c05b147628bc37a8b110a8e242c48486dd0b5d2c4e50380b50ecd2c4602d8a3b08c6280c3f284410af20e8c0ae81e705620dda492ca3b0dea24922d0c9c90b4124e60af8766835706ac0bd45c18b8224e24b9c77b0b3e0d72032c6a500c917060ed85c0899313244b94ae382c22b8c3404b0b8d960e141bc45b58cd2111a23fc5b508fd21fe3348a1488ff1b7c3c7868080b7016c24e83c708fe118c54d826f091610e40b28a748d4b0594585420d833e1a940de4209841a08240bd405b8606016a2e8ce3b0a11016e02d8a370ba201741ef89f30b5623343bd804f08c62934256854505620a9444e8a2f035a1124218816509a206040e7887f02f201f40c84ae98a1e174c07587ec927b1a74253856711b1174602d8a29006a0c2c268405b927a016c23184410af2057415884ac8b97172c2e88ae9145d24f61d7804f08c60b74153857890fb272434981790a1a24f2327c3d3143918d630a86690881185637b81c90edd0eb625a83ac834309043bd80c681ff1ddc373876681031bdc32786ac80cb00ec040406180c2019416e40cb92e215e2036c6350c2900fe0308065034100ae514887d02ee01b4015803f01fe032a587c66908812c3623187e516161102023c04715930b9444e447f88fe2b2442083c7146e2aec5174ac9959228a423f85ab1406118c22086710dea28ba23fcb0d00ba11fc1ef89f2961b118c220857905d60ac450249f3875227ca585c15d02ed2b261c28ac900ba11fc1ef86cb07460de2564c38508c611041758ac896130f1c2bc4485890a2c041164b078ef22c162d58766960728ec47d854695fb332c11546558caa05da56ec73109e10b1624a82c4929b254456e894c8c47026c3118ab295f7092c3a0465b8cb628ba226c44d0fe12be6257848895ef28ec501892685af0b5c51c4af59b2618a2579c5010a620812575c205074a14c42804ae5945a28bc3218733029f0f0c0a785d4933f15ec2e84365945e2794516864306ca1f6c399814f821a053a414c829133d2b8e569876c86bf0e1450240079b9a0d7c0034adf812a) (ReplayFast.packedGroup 6 0x1d9c3b58a2d03a2013c0de8669145503de07b8a3a8f63079c53642b9926a09ec15c47a3946a0254052828b1076165225fc4bf145d1e161d38986837f027c0df8c4a8e032ba4515465583ce1952376c22915090c2e045830a87a30f4451d46a1961a28e2311c0c30c4509de13b8a3a86a70d4c51a468b8d1628da2e1c5c3145500360e7800c80bf017c519434b869628e2009c0131471016e02d8a36808f011c5194679956e28ea1cfc39f147519de5488a348b1302dc3d844f5916228ba20fc41f14750ef60e883bc842320f4108407980f21132251c9291475121600c801503550db600f801b03550d3e51a8273069e1e1a1b4c67b02fa1f4442e435780b228aa18dc6f7095e266c10e426593e213d202cc0b500b1097e21f857884b328e41e4867c83ef1dec3f4418f92de26ec0c741bb890a28ea02cc059145d051e709825e825728a43bd80e4824f1bdc4f8899d0905035e51a87bb0331016645f80ab024e28e402c88bf115a22e406b865f145a04ac00081470fe628cc1da80130a8904ae5708665147202ac34988d703020704356871b0aea1c74389809d0166029c072859d0cea04ac1e684d106ad04ae32f8a2d14722c3c33e82d708c6117451b8a330d9a19ec3e78588824f23443bd809d1451040e31081ba81e3272c4e88a46814f19dc33c859c8147084c51a4059917e02d402c8a2d0cbe02ac051877b013a28a2051c8d1145d017649e8a2880b328e445f80b500b21bdc02e80f100ba049c51a80a3117e016437b807d06da22e41b48a8d0c0a128c18d826d0166029a078cb0f04ca027451440a794ea1c02051c0590dee02d403e88bf06d202ac51d81cd0a8a02740008a290f4628d4136819880b3017451c8127146a1c3402e8a39024e28d405180b500fa22fc1b688b906d202ac02c805d1472028c05a88bf117202ac3bb834d092e11042318a33139203c438f809d14510166517809d1452099433885490d422c3c16b846308ba118422b8a33025627244f28a37072211143028a9f09460ed451081f70e72000c05e82a104da016408f8378814728e402e8127146a1c3437a8a2e80bb1bb405186ed147201f41b683690fea28cc01c8259063601742a240a3814600042a240a38dda28e41e688bf1172029c25780a307ba1512053c6ed0f0a22fc3498103015603c451c807d06da22e41b480a707ba15123c2c0ab117e02d43c28a2e8f47158423e40a78302029c5148937063601742a240a7814e1b2c29e805d146e222418d478591a21dec04e8a288147028c51d4259946a0f3445f88b9095e128412c8a2e8ddb0f3445f88b90022003c51c84d1076a28ba12fcdbb0bc61e8c12f4689890a28ea0c7c785031d08b61e684d114761bb41164127945604ac09388250ac2027451441278d1219643fa87f3117e0db4055809d145215844e48127016a11f2344c823146504ae4c58658824f159c2258a370dee04ac0938a0912f21a2446a877a904b208c51989c90cb210fc48e8a36825704ac5184823807228aa16dc2a705b5201e3bd8a2a8aa71bac4e085528577144415d4067946a09cc40380670f0d207e0af835c805b0ea4027802c903b06bc0dd4199946a128417c831a804b066401281bc86eb02ac2d5837486a701e41a9831e8f2b1e5451d481394561dec32f87448fd328ac32f89328fbf28dc31289c10d111f0e01c81ad14651ebe50186eb10da03fa3d2ca3b1406213c3cac92515fe1f7a3c5ca3902ba0f7c2164769947210fc1e3865882ef246c0bb4749879a10b2380c3b5145d1b2651d89e515a11b061d780f48d1718944e085728c9f12bc2508552888725c4221463585ce20d4519460f9472112c21745c38f06170a2f7c2d71321179657587a50a010a6651d86e513ca0a622e0c9830d990b0e51b817b04ea0b0a2dac6c10bad161e6e988e88b071bac4124389871220722b7c47d14510c5607283148abb0a5c0bc82d90ab915464518a2e80d300dc03445299382141e427881e853b1e4414e44678f161e54067415b82ee056c488444d946a21dc18e4447994228bc65e86c88867260c5574417945215ac466829487e7118451c43f181560dba003c0071b950f9622b843087c732bc23343d78a0e38b21eac3cd078e15521c4c04902ed06ce1c487c2801b003413180730b0d06ae6398c75145614fc51681b303550ef604385e501e50ed651d86f5102507ee1be81fa86f30bbc25641299476278c4804081815602a41ae405b8252105c1f940398072016c04083cd0a8e28ba1a5c1610861020633e8080851f0e54502405b810228540ae816504d2020402d849d0dee0f1c10e86f5145d016e040803908c60a3c02d8a290ef616ac2da83c70dba1d9a02ac05507e10c2e14b858280b70204231844701020f1c02d816502ba2a82147c081007221fc5398a290ef60c0c1d48b1306dd09963bd8b04841b16ac33841a983a208320b7ca370f8a26f2040ca37010200e45818a2e81470dfc116405f85be017a040ca2f146e028c04083af009e28a4185877b0072016c2318303051e0f741ef8a81095a2334122816f08620aac15b81a9131206b4268818115f60992147c463161e1b7446842658d262342040ca2f01460e8c181834b07be0f745148a370072118c2248a81048a0204334866701a610c453785a1051e12b2122c8411575089e206862a8103))) (q (ReplayFast.packedGroup 6 0x1f0451b410d821a19ea494ca3b0e1f098c38747fb8ff628b208fca3b1076279c20f411d823e04c41ef811c924b02d4055835c8e7f1db4569876e819f033c39f828a92470f34216491d8b3e121a334c6690861205e56d881714ed246e51d83030919101622e840483cf079c4a743ef930628bc17e87db13ca190c399810d02720fbc4a9491594761b9408d87ee9223190c2e0451394ee283c4ed8512920300e42f08a2c91e31404474c4850db6223235aca39069a1ad2473c47b007228b237dc6fb076d23964f7899288f328d403984788583058416045f187a617c2470c5ab11cd233e51485ab0cc521c651d887116022bda2f8c1c90d1d014e2f880529197176456c8522820f2fbc5f688d3020e1cda39ac44b087e28dc51587830e691cee39d8a2e8d1f0bcc3474879945a013c43c47999ae628cc2998626854b25fc3cc8a010549152e16c83668a3f147c2a54889874e0c041b7455994660a1c2ac474f945a317c29f888889c3111c53f413d827a13aa0ddc7570e9e28ec4e281f30375136e51485ab09b511a622184e080f30a8403c817a875b11a41d64651936228e230bca2b0a1a1fb217fca3505fe1942309c6130c2e276c6bf48bd93de2aa42cc48b1809e118c2ac47fb93061fea456ca3908c6110211bc235046d17a62c088ed0bd1188e3bc856b13ae188a060c0c10199229e2d58630913316ac4c645f9906e17e2445c8d302222a0c282488998d229ea2b1c563146d0f9e71684c107ce28da175ca29119a1694175487f879a0f4c42e482785ae13b2395c307109e27f200cc01f00321caa410c6f5145d136e5208a2887b728a426d83da90171e4c23848079976333a3dfc111111918de31b89408f770c1c17989de82db1b6c0b647af946a0bcc250844c8f47233432b8a348bb715ac2ed479585561e1a3bfc84314dd0f661ec8a47136e26d23b9c66705b1100e1e682d708062542204c3cd033e10244a547438cf62532395c2a104e629c2355c9e5145d1a3e25b88a686a30d4451d4661959628ea300c2870cad175607787ec8b9b22b451d45b985ae118c4a48a2d0fa21a8c50845b38c8622f444c459982fa1ca42bd872a8b071efc0be4411945e1e3c2c084108aef27dc51641f783ee28aa2b6c05105ae1aac0de45638ac62b5c2bb44f388c61f1a094c3cd02510d164f88344808728d4150844c804b28b41508025008611840d384f28873234c3ce8a5f03550b0621f84630871094e1608395057a144412985988ad309e410c455b852e22b22a7c3a306ed14e648a8a388a1725d45168463161e28aa276c77308811326312856c8947215c42c86930f5d0c6651a84af1382202c18c443594ee1d0c6c44405878214e21c9c8411111058e2d981630b190dae1c98a3484df09bc52e43538f1a23921a8c4b708090bb62ea810d07850b9e51c81611429046e08d8a38826702d40f9411b90820b9c1c28a290ad61e0c0d988fb108e0c1c424862513820e9c28183f1016602bc2ce80e50dd61a4c08d850d03fa1dfc3f8863f026628b40be82cb02dd0b9e420830714090b2e29e867c8237210418386250eee270437585690e16046c1658841060e0e9c1a842cb94522a642768a04857f28e421f8b08857728ec47d89228483110c264422f8c3e29aa0f4c821146506862bd888b1105061621f8a3882db1e740c281aa825f28e41ef865881af0e9c50940c788960b5c21a40c5852e0d92011c0850045028e22b84611489019e18382ef0fde28d2015c84f11be00ac2dc87f5118a280a015c8af005500f61b682ec805700ac2dc80c5147218043ec88df079a23ec01e8a3700ce14ac33e8a2c805716e43fa80c51472180442780a305ae260c516802b069605b421f812f145628dc288850d145202a45268a2909462784063402b8146260c51680c5147216e40bf802b145d028e2dc80c5147205fc05180d7005628ba06bc08b011202342928a2e814716e43fa80c5147218043ec88df01ae1fd40628a390b7218043ec88df02c205b409785b3104e08bc28882e7142a028a06bca2d0a56251c0978827045e0b9c288843f0147112c15f8a371456237c3fa85b90c0202243ec803d011a09ec0518a290a1a04bc34940c58cce28aa03aca3505de0d4a033c5b90fea04bc2888a390c021f6446f843f0d1e07ec1178a35130623345168a29145600e42c680670fb2237c4f1884f1116257c44140678ab601d451788d1013a0682015c60113c6213c46886f5048200ac4d7854f079a19f2015ca3711f6160c1228795153e28d4257802b14561dec06b87bb018900ae51a82f90482196403381e907be0f740158806818b0ad4062422f8b66209c09782e7057507a637b887e82db01442958527145a181c05a836b06721d7a063c22f018d028e1178667025e142c2e681e900fa01ec4f087a3014500f63fa83cd11f6181451b816102da28ac21f8a2d0af214ac4c18661128e0b2c0978a29007a1a3a456c9e309462b9c2a7474394ee1d0c4168d869133067c3218878871f15ec1c788828f6f0bbc3db487f8902153a319ca3b078e18ca320c641145d21de2fd83d690db27c425b86cc8adb28ac349856c907b1e34238483593de28ba417ca39104b00e4515400992fe0022411ca3b07a62872004c8f100110fde288828886eb0e9c1ba423d847a28aa02dca3707ee2a6c02d476b8a9a) (q (ReplayFast.packedGroup 6 0x88c1d387411152181c3c28b0710a602cc268850b0c1e209c5198a2f0f121e4420b83e1028a1a0c38f84a103721c6c245886d14ea076c3d14145946e18942b18573028a099423e84e30e361c7a25dcd5d1b5612ea26dc71d0e361b3225dcaa512e2361c6c48d65105a22ac238ca69069e05b2198cd5d17b2035419844179382128c54f433192e22a946b2810704aa22aa111ca3907a6088a195ca39078e16ac1a68538845b0cac19880f2818f031c3c78a2e818f21c45158a39007228cc2d588cd028615ac0e8877900a226bc51b89d70c4a1c2c1168a0113f6280c5178ab30e2a1c4441481010f8a031c0b2815d04ee12ec4ac87cf12f61cb42de40c79472040451b80c714720f4c22e842c818f1ac43e780c6845b28dc20b8a390b560d3446683a70ad61de44eb86250e161d0452688b309b6064428887c3131208b42388a2e882f16ac466856b118a293441f884303221a4c20b8178818f031c36644718c1e1ac220bc64108e1042e51983af021607a20a1c0db01b2050a085c08310de03d408584168183076c40489a8817f02fc060403380661b0225bca3b096e0f4c246455381b20a221f4ca3b11f6154a12dc3e91c76096a29dc7110975138e227894b03b626a225dc7150e521f3c366447191fe18720c9c0b519a9046651a8119032500f626285011aba053401e81b6882b0c0c1bb43f9946e10544e34191811602340c843ef91f6266c58143d989c611444da43d7878e0f4c5308a36864717ec21385fd07ad0c7651784470bc2326217fc53f14d214fc66a88ab193226c217ec32310d60c74514807d072a1de42ce419991a606aa0c2c5311932111a0a1c7790bb5050602884ba821b02d4055847081fb197c3d64093846e299c2808d711466053408381b680f7050403d89af146d01ee517809308a228d403d8aa2812728cc4f2807b028224243ea8001127a024c03d8aa2812728d43e0899b137e27fc4fc876901261b2c514857d145628a44df877b10b62554253869d0ba614ec34887890b91024e0978a2b07be1da412080fd002205744c981cd07c61b6203dc14114660004046809305b206b435c8a3506fa050c51981410126023416c81ad0d7228bc37a8a3506fa1fcc048855d033201ec514893d14060a745678917136e26ec0c28a33011a0244049855d145e0b643ea8141035a28d44f286b906fa2b3c48b82ff0dea0f6416b89830fee13442048a2b009206f40e888fb049628bc516865f05fa260c3ed83ef119604321ecca330be205120c2c775030a25ec2358144830b12e446483d882870bfc35241418282050c5158a2d12ea24f43bd835d0f1a28ba0a1ca4d1451050651789e10d2a28b448489e50392190c51989830faa254c0a1814104f60f4c49a8185144a1a3c51a4185946e06141fc49e19466023404880930aba2a2234aca2d14661f544848983145e0e364f2838c838f0df41bc40ad91a215340b3869480df02b40e3806e8d971b2c3e4416782ce19bc51648c7918e14cc51949df95ea2744314474f846a1d3c62649db954e299a4b8caa512e227464ed8d7a93970b5c2bc46d39452167c0d845cf82ae265c2cb425f8782116c12f422f8cf605f4369822e8937173c0d485ca833b03f43128a370936067249cc08f01221bfc49c49c7946e0f041fa49bd946a034c266493f94720bbc51a8039145508d611a8a7b141624fc11b402d875228cc516802d03d126ce28081ab14cd26c623983430435269e1d18a12933b312c262499b937e11444254993947211743c544bb809e12ea43cca2d049621e24c8c77b08e119b6516866d151d06460af877b0321262e47d882314710f0e3ab875b0785080e1018a2a92ff08dc533497d8d262382414c8290e5124de3518a168da3169449b4343995a299a11dc95b0da20d0a06ac0d514f6282c49f8aa6838708ec0e145b988b616e21ecc8fb07b125c66ca8a0c92c7365454e46299b2a18a2309cd931539102e205861292bf102c6c042d385a6184a4a7c2d31b0108ae666822a8437333410d41bf837e329a005c1bf0015027e04f8ca49293027c653449f813e002a11ec23d093d131611e84c484ab08f46514235846a09522efc2350bbd035606a82549233112c16b857883cf15140f3407980f228d2120c241146d1bc60b38ae28c03180451c4135879a04d22adc55b1475149637986f10a491c063808a288763280c48c41f5921607d206ec3b101b904760ae811c928f232c5164405880a28e21c0c2ef0701154e2a98a3a8633271418c483992fa28e2033c30300cd17ce2f98a3a87270e4c51d46fb90921bea029c053145100661418018806302cc01840579072015a30cc5a710a518060b08604899328ac3bb84c889c30f3432c41c3849e13840e14531945e32b4298880686171b7c04786650c320c2a178c2f10c011276257849d083d15be01c8a2a88a3114405a8841060e0e9c1b7452393062b92228ca2b134e268c4208849108e085c04e80ab0add0b1e2588a7884a311441284135878204d41634221945a260c291400d8022003209ac135044107d631f81f4916303644b142818c7e0a022ecc8b11465106651689830bb2078c0be43e38fee260c3528a2c84a32bcc1f140dd84a212d406e43f988320fe24a0ca2d1306149249ec93d0b562934514493d8156085a1c0c3810d2d24d6250849d146a) (ReplayFast.packedGroup 6 0x30451a89c50d920c1c00782590a720f2c5364105946e245451540f5935e030451a8a2f001e00645158a3713ae1de436f856b0c4a1c2c370830315120e9c09e876f03e219fc35840df816a101a06cc7290375030600780be8023100c218400f8b560a3c51d8a2f001e28d42b588cd028600440ef88430aea26bc51b862313ae293a008c5ab001e28d446681430ad628bc1478a3b00321de400889af146e06b45158a3513ae1b7c31286c7156622ec0a84011905e28ca007c28f147616ac3bc800f0abe004452680c0802300642d5828f147628bc36f8a2b0ef228e437882a1001e228c17c837d01be004451c837d05f20b5c413878b07ba12b2008c4a1135e28dc0288011079a1abc491850b091a11844f884b10d6e10ec222855f06fa0be430383a70f0a29343188357117622bc45b8893078a1c7c46c817d010e04543e780f50b1e092441680d909a5037e36f87790c0e1cfa06cc0bd077d004651387290cb6021c2ba87431442076c4f883a70681003e1478a3b145628e40ce837d05f21de400780df01b2051439a8001025e12b2007c28f14760be45158a3906fa04143498001094212b4008800f039a247a082c28f1476006451786df14720a843bc86f100a21cfc08287f704fe1b12150c0190dbe28e43bc86f106fa0be45198463002610b41ee8abe851f1de400c86eb051e21c451a83ed05de0bf2147c6eb00321de41f68a03145e26bc51b83ef146a02d43c24105803228bc36f87790e7e16ac3b88a030ed228dc14786f100a2198405a8a2f0dbe1de41e68a2702fa1ca417a85650496196c26884cf020a0fdc2c2428f945e1b7c35b89f10cf109fe05a8779100214442c282f509a109963758a030a51080633d84748033006436f8a2e83e315ac3bc81430182027447741d58e6215ec2e541bb89e205f2016c02d146504f61af813c836b0df455f41738f3a1412019cd65006504f6147859c823329a421c8254821731cc63a81b509fd0346501820c818f29a423940c181b6154a04cc511022d00662f380188067257c4b840199456006402881d1074e1d0406380190182026400c861900660e9c51780d1007628d4177837d06ed03464f283a7052e00dc3468a3506fa0dda063ca390ef228ec5518303135e293410b8a35140a1b8451b80b30ad6275c1ca862509a2039432c8a2f15661f1412040c19512135405a837d037628d204cc019147201440e883a70e821de43aa875101320e9c5518415135e29344cc89a3146a0e5451b87010ad60544312870b0e5228ba04cc099059628dc0608915145d030651a80bf85de25da04cc3a7006a02cc0b2858514260dcc2888a35072a1c12041c54501ad00ee42485ae806f0a5c2a34033874e1de45518415135e293451a86e1072a28dc2b58451138a050c33187670c4a0464385867f11f604f200cc0190f1e28ba00cca390d4e0744028803302c200ec0198753006e28ec00c8a390ed228dc0b0846b018216ac4068a2f0132272426d88b90e3d00ee51983af016a09fa019c019117e28e400c86a7006e28ec51585ab03a201441a68b07006622e45158019006e28e42d580bf146e1994060880d13921c7c517871d0e36208c36640338b561de4519810b08c60ebc51a803b113a011c334802905e60a8415382ab010600cc19040bf935e28ea01bc0191172031c01b8a03003203442d58051016a0e9c05f414581be28ac34984f8818f00dc4388a35147216ac5018a2b0946031c3448a37087e28bc1da83cd03aa0df40f88318806f00640688a2b0ed228dc4e08a2f06160b6454f4019806e006451d8a03146e0fa44f28a2e818f28ec4e08a030b56128c34440bf877a28bc38f8366806f031c51a82ef006e031c17e8a34806f00645158a3b0b56128c51d8a030cfa28bc1e683b4803300643c78a2e803305145018a39018e0744028801902ca057419840199456031c51a8a39033a05143a882f30d4e07440288201146e00dc0638dab028a1d5c66a86a718c2002c6258bd901aa06fc1278d5d042a28ac51a82f31472280c51782230ef207443a88201146e223c2988a7f05a610346568789033a39944fd8a01154e38ec21e8051017e088c51c8995129e35c46b2826511561f844ae801914d102fe05f862d074e1d0445d88b706fa29343c28bc301661344216860f0fee118c18b82031ae20cac4558d651af60ba46d78dc5028e228c4f787d90d06163c3a18173071d00de519829f08c60ebc1d684f3103a10c401483eb088a0aac15382e1092600da198ca3505e60e9c1be874106f2134432b84a103720cbc0ca432b989603545158a6908e20954242836d000a234c0bd4019803205b205fcc4b17b203546d58a2b09760cc405f8bc284cb28e440c881508c61d244a6420194720f1c29c41458b5605141958a39069a1a9c0638a3505e6088c51782fd146e28ac22485ab074e3574630800b18962f6406a81bf049e2a9c71d8a39146a10f46d581d100a233545838853082e0854732826510d229fc169840d0e8229343c28bc3016613442858a331ae2265465688ab066235946bd82e90c5a36bc6e2814710a2080217ec37d0c0d0ba66ae8bd9189628ac53b84351b0e362408383a505d220b40b64265946a0bcc5348c75090a0db4250867505420bf41398078828b0e54515832b146e28e42d5834d018e28d417981d100a2))))) (q (q (q (ReplayFast.packedGroup 6 0x100e5168643130614b43cd833a87ef279c4c187d90c860a5c4a940c5945e28b43c6877b107a197c2d180c487db18b447584e504ad0fae64c85010f7e09421f2c5df0e9d0d7e552835e834320dc0d043d7947210ec1f241a193de06821e2cc4b04690666533819913390f0e0b0822283431f6446f81a0877f23d44ef40ef933e05f2074c0e901dd01964518064877b0744125876c875b18b443a834c86830a540c6432381aa312a12bce1704ae0c8c3d382dd06810e9647585091c2e1e9a1cace1706450dce6ae82d286bf18ac1abc75d069b13944898645139e0b747198341831a142416c42439ba2090a12bc2570c8d0cc643d8646864721ec71342f79b8a375a174cdc30c5d0b8e6e18dd6849f127c127400b8016093a16ece630c950b6673186088577399432542a99cca182a14ace650c11070603e81c084bf280c51d4259879a0f5a12ac2dd1475090621f8240847b15a451a406980d228e2056c5a7015908ee17b865681fb03f45164191832228a210ac8430da103fe31080fe83fb0b8c51c41cb84be28e208ec1cd023906ae0d5823c8377059c49141ab846a095203ac78f0b3e01d20acc15f05d1051e206862c807b1e7401e41458a1e1752077c0ef0ae101d629085ed0bd100de43b85f7064500d60a28a35006e051c01a89c50dd601d41e680b50a062a243558554828f00d40a28a35138a01d41e688410dde28ba0a2c2ef05fa00da09dc0b50259046e31d8961089d00d601a8a2e80e3028c2184035806e28ec5448075147228ec1ee8037006a28ac03a8a3914760f1c1e6811b146a0bcc51c8075147600dc1e683c71456046c17e8a34806b00d40e58070823728a42d58a370c4a1ddc4eb816f119a15ac0958ab28153021c1e14075806e046c05487c90276280c375807511f6051451a8a4d0551051601b811b01521e1208dca2f145228ac09d86eb00ea18940a28a3503fa046c51c803702c223ec4e087770cfa1cc430787df0d1623543b0884a828b00dc1be82ef0c0d04ee51d8a4d147600dc5448a39006e05843078a29145e24ac03a8a2b0c4a1ddc33e813b0cc200da09dca3513ae2334467856b0e16143c3584119816a101a056c667112101d633e8a36806f01d4517803714b2280c52681bb146e2794375892706d501d651d8a4d006d01a621f8404806f01a401b80bf146900de0348075006e28bc51c89c5015a28dc47d83a7145227e44ff86eb00ce150454c8a05016602bc1ca8543094e11d432c84d1122a28aa056c3a7087e19f44d78259079a02b418386c9145d00de0348037017e28d201bc075006e28dc1f78a2e806f01d451486eb1456186451789af006d02b62a087b90cb101d603a86df145d01d65178a2900d228ec1818a390dc21de45518a350ad60e9c1b780b3015e1344502839501ca28ac03a89af147501d651b862513ae1c2c32c84430d6101a651485ab00ea28ec50186eb10e228ac2518689057612bc51c8a35146e09e421f82ef06fa01a41e483cb038d01d603a8a2b0bc228ba03ac331146628a45158769028a28bc66a833118c228ac0568a290b5604ec3b48a370dbe38ec4fd8a0114062f0c0d58a330ef228e445b88bf115e0df408c829b0dae20a403a856b0aca19ec03e8a370c4a1c2439c827b05b101d61be82f3146e18947328bc30bbe127c4a4824f1ae228cc51485ab0ef236ec25082950e16357425b815913ae273410a8531094a36ac03a8a7f14d20b4c455840d03e235941858dc31af6051c11d8a76828b28d42b58a2f146e112436f8625145216ac3bc88cd119e275c0d6812b03221c2c0bc86b10bba19fc0a242e982f21a4c44842d98b7e0904270423b8d9e17d439b40ff8c7608ea056ca2b066228cc51485ab0ef226bc51b8625015a28d4466856b119e275c0d6812b032203fc373867f0e161ac451740ad815a28ba08ccbc3046e312a056c331146628ac4d78a37147210f466a8bc30bbe127c63081ab1292093c6ae82151c7618946b88a290b561de46dd86df1516229c20b8671015a2f647328785016602bc62584d1046e32b429887f7023229fc45582d3132a35944ef8d7b0c560ba416c8dc3028e23342b589d7025614ec3854331947228a42d58a2b06820cc451743419476280c37584a301a20aec41c8a36866328e45158039146a118c51485ab0dbe1e2c1a081650d0211fc0e8804f075e1d0419881c6868328ac51c84630f1610b41ee8a390072071c51a433184da11ba04bc79d0db6025a18ccdbb06310cae1c1837686430e8c4c343198bc60b646e1430b9b7618bc3158dc3087a36a401942d98c2627444b142a197de17fc5f6428f97de2fb408885ff14c909fe6b38d7b102d007e661873b1981007600f801d09cd005e05b80c3118d005600a801709cd07c66ae803283bf180c08f41bb947627941f441ab989608d204bc965035501c626883df012e01c455a41458dbe1ddc312873f0e261c2a008c0110cb104ee007801902761b7c51741439456312c3ce89da827728e43408222825f28ec4f18984807728e42b74037807600da096c3a308390416176817c81eb144c6d740c1825a04ea007c0f51476030451a800f1092271400c86eb1472168c34086050d9228ba007c0c1146a03d451d89c5001e041405585a7052e28bc28186c8820b030451a80f5145e041407a8a3b00321bac51c86810c0a) (q (ReplayFast.packedGroup 6 0x7d401140fd945a28a4515877b0cbe03f449e835d0f1a28ba0efc5a5052d054e10d817081fb008c51b8a39145607d407e411f82a616e201bca29006e1a6c21140fd945a28ac51480fd076228ba07eca2914561dec516865f1472008c5ec80fd13c628d42978e211b5237741d48a2f0c861bd43c688c3042238ec41e89ff13f2169c503829703be047c4dc821f18962f0c2ef8c99013e0f9466a81c3088e29fc3cc840d145a197c29f8a391c2a28dc6508c5f145208dc4d881f1049a28b432f86bf066a175a126c423075a36bc3e98251066a16d4254421f808a0b9416840fd804628e451b8a2b01fa07d20fec02303eb28b4514865f016a28bc4f286430dea1e341d882ed07460dbc359846d0c0a1e5a07eca29145628b407e83b1145d03f60118a29145628d45e185df1932027c1f2844719aa29fc0e1877b145a197c6dd853f1b52328462f8ddd189608dc4d8840b081a28bc37a878d1c7620f42d385a3127a077c6b981f1158e0ba407e41df945a1aa440a838c82971f440a58a42834708c4170417198be0b0c516415584f20df44338906818b10f40628a34829f32642c8835b018a26ca09ccaa506ad041e57a835e820b32645e1823714ce087c51440fd9aba1e846b28092818b007c3e58844812738846dd8e1504ae28da046ca3d02f9008e51680230cbe28aa011ca390046208c0118a3b060628cc517808d1452008c51c814f14761b8451686431306024c1e687f907ba0f7c5368a2b145a1e34354852b035a235c0624093945a1e34354852b13061ccc3218ab101261f3c3ea894311ae04e40824093945a1e34354852b1306024c55840c5889210644a080d30aad024e0dc87d513e2235c572408d945e008c514805b947228dc51d83c70c6628b43c686e113aa26445154023945e1bd4516878d1452008c515877b0cbe0ec43088216804728bc0118a2d145228cc0a7821110761bd43c68a2b18961dec32f80fd0762184402d808d137e204c05f80c4811b28cc5168a39146e10fc4c1808d03fa05ac0b4828c80b728a40a78a2f0046084437a8a2d0f1a26442d38093147228a4519814f146e10fc5178023042228b44c1808d078215e407e865f128e0a2c3bd88c313f227fc3c686f51322169c64c8bc307ca328429f8c5f046e33544d885df013e111c53f8611076220ec02d80bf14a6100432182d907ee09ec0f68399023e05c433b85970f5226e42dd847702aa237425e40c594a6288a049c9bf03bd023651681f50c862504046830e804728a40118a2d145e024c54483b11455024e51480230dc228bc37a8a2d0f1a264451540239466053c51786f5145a008c3f788471092250431e8a2a804728b45198983147228a40a78a2f146e10fc01186fb0ff6068c351866f03fa105a011ca2d1466260c51c8a29029e28bc37a878d074e28ac3bd865f0762249405f888906de140c529830501261fac011860506c9024e5e185df1932027c1f28447049e32846568cb718be312c11b8a2d145614fc533822b047e0dcc51c8a291466053c51786f5076202fc6d4840d0f1a197c51b877b124a0d241c182a10a56190c4f282ed1306251c213839d1bba2f6421f8e151b7638ec6b88cd5018a26c41f583c1020e2b1c0f88d670af20c646d7845308b235744898dbf040e024c12642d9945a260c4a28909126e0a5a161ca2b189614fc4bf405b947228a40a78a37078214e42978ddd1ae22b1c5e185df1932027c1f28447049e08fc1b983bf145a14fc1cb8e151c76317c1d382c30f0a0dbc1d68da90d6636bc66a847b00b50a3614687b084af0c646d78dbf04ad09fe13f8dae858707c405f8da8854328b44c1864306750a3e30b817884af139448989cf0c920d3416e8e2d1c5e0634212896b05b221141d2424d849a14bc1f6424d9b760c2c28c84e50b0e095a0f3c2a10f7d0716150888c820f35c464c81071af635746b2407f97b22f0c514875d05c636fc6d7828f04fd016e5ec8d7119322f0c0838d7b1aba3592011ca37087e0f0451680b5051a0e9c0fe869f0af2260c0b581690d661fac4a3845308b207140f38607010a22041c1837b00fa093413d807f0b2e12bc02d82c30046074412388a510aa0d6414584b3068d093605a8a37138e0fe41268022887321544ec890c851f0a3c128441391121ec2083cd71146609fc53b810704a10ff60888250843f179405083ea829f28e42098a3507fa28ec5168a29154616ac0a786f7145e1e344c88a2a829f28b45198439130628a451a83fd1476128410f848b073e28bc1e689f10f1a190c49787d50a4a053c4094439946a0ff451d84a105e612da21ac65f11c1104e1fe8a3b039228d45198a2d08261d6c3b087570cc20e7c2f883cd13e2148a209c3fd1476072451a84a1043e28cc5168a29154616ac1cf82f505e617c451789f1123e1e34488817f0faa235c26f8a2a87fb28bc1fe8a29145a0ec4515440591f60ed217ec2ef05f90ff605f8a348127317c1fe836d01250ff66b88a3318be28b40a68413012506de6ae81b686ff1414262421f947228d451b84050dee0ff45198405086a28a45168a2b147222541bf8001146e10fc51a84ab06fa009c10f83cb06f110d605f8a34882f1f541c6c29713060e32202ca2b080a02d451480ab145a1dec41e8a2e882b23ac2c385910a2a146217dca3505f611e2202c7851469) (ReplayFast.packedGroup 6 0x5520b6c12901a214e451b403d807a06da0aac2b90b29050e2868704827328bc51487fd076228aa09aca03017d046e28783da822327bc0134005828600140cc40fd947603f414c405b8c1a016a084cdbb087a1d72083c405147503ee51d89e311f626fc41d841e81e72f6424283fc81ab152c51d40b98abe0a22051c04f0935024e517857b0e6213d2036c9ef0c861e342cc40699b7610f40eb405b806a28b201bc78d114d00c6514855f067d00b64f88af8804f256c50d402185ae118c2bb401793e221fa008cc99189632b42628a2f145623c41024007800e28ec02d89af146d001e02d8a370062001a004ca290b3e1dec5284007945e016c51b89af000e00440108a29145624743008546800f28e471d8a371452016c01680110042009c1e383cd087e1bec7108d5d1786177c64c8055013e28ac6258111046a35c422381dd002e01b46ae8bc30bbe326402a809f189608d422381dd194228a451b805b0042004451581111ae238ec016802707960f241e383cd087e279437d8e211c2a058405c834b0d8a0f5c5298461000e0f241e580b9074e261a003cda90b3e002450186f513f21dec3b080370da637741a48a511b760dec1c18427040e01a4313840d0126001c08d8122812718ac1a6875d154a265457e8cad196d01b666a859f14061e3c37a877b14fe37740f3876f14a20b4c4ca86c50cce199434980370fe21f546dd86c9077605540918da9081a18ac03685eb13e901b670a8427118e04e2034cd89118e0eec03687d50ffe20142638178802f35745e185df1932015404f8c4b046a111c0ee8ca1145228dc02d8021002228ac0888d711c7600b401383c7079a10fc37d8e211c2a09e413a83e71b52005c51b805b004e0f2c1e480b914060d241598068802f335423d859f14061e3c37a877b14fe31846ee81e70ede29441698995046e1b14349840d006e1f546dd83bb024618ac1a6875d154a00cc00b816d136101a60b08225082500de09a81aa804f28dc21f8658804328e451b8a3503f607d4013853d004228d41d38986804f009c51a4011946e004401b83c1147100de02d867d146d00c633e83c11471004651c80d5079a00dc5148a2b146e0f1c00880310a8e28ba018c3cb079215141e383cd146a035c0348a2e802328dc06a83cb079215141e38d5d1786177c64c8055013e312c11a844703ba00dc66a8a7f05a6016c5018e3b1bba024c5018a3701aa0f2c1e483cd005a016c3ec89e3020e20ec24e8545073a10fc1d387b114da0d240b280310092262419c8329066e0cd41c182b30862004407d82ad01e6118412480a302120b241518208820f28dc501822a8127035c3d88a6d069228d46d48165131224fc2068cad055a35c400f8d87132a35941858a870125035602d867d146d009e51b843f06fa009a034c77b140616ac24b88e10ee60ed201bca37006e01a406a8a2f079a151c1e38a3881ab016c33e8a3680d30bf451a403780b628dc05a8a2914561dec6258d5d140627fc4fc8763147238ec0b089af0cfa285403483cb1ae2388411e805b02c237745e185df1932015404f8235088e077470a8a3709aa0bf453e83a70a6e36a4018804913121d7c19380d5006e0ab446d8dcb05a626546c38106847b02d43c28a348213296c210841b021107d651a827903e908ae51a84ab06fa0bbc11e832d06ed0896024889682e72f0c01d88d319322f0c6258235194228ac4d88173016e025a0a1cc4b178628a40a1837e82e732645e18c4b046a32845158a29007605cc4d841ab91da1f6441d80750355079e0b0816712e506ae14588e483472f645e185df1932027c2238322825b08a40d1411194720b9c473403b9932312c11a8ca1145606ac11287590fc632644d88759097e025a016c12d0dee00ec0168a3300b628dc514859f022104b651b812d145228ac016859f146628dc01d805b05ce121c517412d8be628e2088ca390ce2285201dca3700b628cc016803b147628a42cf8a2b0ef604442f98a38822328bc3c78a390c2a118c1e384ec807728cc02d8a37140628e401d8a15146a057409682710a89035664c8bd901aa32846568cb7145e2f0c2ef809f088e28a457e822b03ce131200fcc9917b203546508cb71786007c3ac821b000a082c08884c4805b016c016824d146d093e51d80af016629d41e8424d94660ebc51d804f1472118c1e385f30ab21f9453a421f993203546508225035626c43ac88e3040d083e1798078803f03546508bc3145232dc3ac821b003e0dfa016ca2f005907f61068872805b07f4515805b146628e401c8a35043e28cc0fe8a391456016c01c8a35041e28a437a85ab076208343ee802c843f0ea420e420f94060ea420e41fd946e016c5198a2b147200e451a8a15015e02cc0ae83fa83bf0f1c16041d38bda1afc28f415590ca055202ac09f049d009e51b84ab04f2009c41880550649049651b81d3024a077a047c08f0df20d9a0fac37d05f5054e64c8bc307ca32846568cb702a5077e17a83fa8297055c4cb814a81fb16a40ef405b804603f402d80b5064103f65148a3900b6008c1078a37145a03f451d83c714561dec51789d5107903f65168a2900b6008c1078a2b0cbe1dec1ae878d145d016e07e8a2900b628ba07ec0fd0046146c51b40fd81fa28ac5168a2908f628e40fe8a3681fb28dc51c8a2b01fa))) (q (ReplayFast.packedGroup 6 0x14408a80b5019903e651b80df145206b434188d705d6085408a8087074e03e2038c1790a220ee2031ca37145223340d685ab145628e41ee83df020a19ec03183cd08920f0c1258161048a01c416b898315e204ac1e6865103fd04ae0be816f095e12244f88409037a15b4024874b02b101c64818a370cf608a41188a3902c2289c510817d13d6277407f862103fe25e44b7896d148e062403841219452233444a86830ac205440904127945223340d685ab020a046444a8ab10cbe1a0c06987cf0ac20486265890f0205046651485ab119a159c0c888d9024226f2082ca290ef6143c38083b90d2503d65168983145e190c51b8009035a28a44668a390b5614943c68a2b112a11243bd865f09be034c4a0822103da27ec5008557077201743d486870d0a1f143e7853504b22ae2026ca391466118c51a82f30f5e01cc268804d113a0a9c3ca40df835a28a4224877f10f9010e51a82f3094228e45198463008e083c02182df050609cc039889d009a05da03fc81b023a083a03bca63047236fc32280bb0581018e0b087648077222c0db40338316090c0c6878104ad002601987fd146a20bc01980df147200ec4118e210ffa28d420381931b520c0c1d183f10a6637746dd8bc3145228b462f83e5037e002c515865f0ef614fc03b803314720c0c00483dd07be27ca004ca3900661ff451a8a2b00120c0c1d183f1055a0e1c0d8803b14521dec516865f0f2618542f98a370cf6037c4058823080e1f9c0938a2f0806190c07080630d0619b416b843705560b5203bc0af0166093c2688a371c2606e426089f1145e32b40c28449107a2ab43798a7f1932054c11f840b00ee23f44a08d7303e208942728645047a063414a824d139e244c03f8c4a80ef28b429f8c5f193213045ec8e211b7628a46258813020a0924552822509ca191411e818d052a09344e789130eba01fc09180271ae500ee01987fd146a0c0c1d183f1023228a44d280df105e28b4515877b107a28ba019ca3900660f741ef8a8080670a8433e82a1006a00ec51c8303195a01dc0d18bc30bbe326402a812b19aa29fc11f8373140a0dec1d3832b154636a45ec81b9096a12c400384c1104638846b88ddd1b76384c32c843b0556312c10384ff1aba361c262821f0a0200cc3cf80f5029a08946df851909ca0bdc13c8ac30c8a0e541284077854219f45518e13025633541508035007628e41818cad037212d4258800709822f0c2ef8c99013e208c7108a2b14521dec6ee8dbb146a36a400486590876110c2228c4b073608d403b84470e4a081c53f81d70eb207c411284e50c8a08f40c68295049a273c489875d05c6048c6df87e904fe318411b814e82570c0c29b403b947200ec1ee83df150100ee51582a1023226644d089ff13f224f401a8007058633544d78e1309822f0c2ef8c99013e28a43bd8a3900f6268c4d28d71060637746dd86590886312c11a844703ae29fc01d893d14521dec517878f0ede1a4c1db8aa3146900ee5ec82171546281405780b3146a36a41c382ab056235740b781ff00ba361c4ca850502562a94104803b0eba13943cf891314c60cc46df88eb072a0934115818d04b638c43c08e2113261952161c3030a6d0a865158303145228b401187830cbe2a645448aad145d002e00581bf878a06fa08cc11905421ff44178a34854302fc51c82a107ba0f7c54042a1951233545e185df023200d464c809f145628a43bd8a2f060628e454c88d10cbe31841e2844714fe075c4d78e1302ce0f5c6d48a350586208c7108007098237746dd842f085a06e4625844508c232b4258823707361c9403b82070eb20a82161c119006a001c51783ef017e28d2160c9cf04a10a860f8822509ca191411e818d052a09344e789130eba0b8c0a782a082330c0c5148a99145a28ac3bd865f058204644688a2e858328b4011826f94520c0c54c892b15122632095cdcd024604ac43188610b7d031e54982d4803b031c00e424f94760c0c137824e803b0d0c10d4015803a005410542bb93e227941cf42059b7610f410285330411074e28781d284f336a413c42b99162039c2e342b3946a221c3de42ad8606153a154c8b10b1503be4b480ee854716a40a1400598c22f0c6258237000908166b882051aba1e7a0fdcd71114207ea137c3cf061209ba150c27f1b7d0a265148a35119a15ac421859302a228a43c1856b0dc60a2430f872f0e150a2651488cd0b4a0c5417542798512029413c427f9ae209fa146ca29119a0e1c26b42899b5228d44758adf04f335c420a8a3284eb13dc56281e284af38c412d4251849a09441a041fb9aba07ea081ca2b0f52040c0be408f85e612da045ca3b0116023a128ce330551062e719818a849b38cc2e842499ace257a11ece3b057508ae71d8516844b1034174420995ea18aa102c6290c55080e57a862c83f7144c4b141f58a2636c20f3ca0306dd01b636f806c8043116c01041dd847e0dca0ebca7f03860dca0a1c1431451039651a8a29119a20dc2d5804181ca288a018c9d7145228d44668a2b0ad61e0c312819914ae1c2c39780410a1e1d140188726835728ac3bd87450fd2288a046c08d1469042e6568c4b178604140858010833328d44eb883f0f69039e073859a82b327240ac403d9ae200f451940cf946a15ac3bc82030fda110c4b68511019e) (q (ReplayFast.packedGroup 6 0x28e401c8cd514fe077451481ad015a31845ec8d71048a2a54016808f1c420bcc2608e130cb21234625843b088a12c425a801f09fe042c5638d5d03f6228410281090472191411e818d052a09344e7801500d100ee4178a32802b07d401e8015029900b651b8009035a002c5178a29119a00a40e78a39145611243bd802d07ba1344352817f02f20ee42888988805b2f0c2ef800b039200a401a8c9900aa32b40048a37145e36a451580df034628e401c8cd514fe077451481ad015a31845ec8449023209140e68dbb0cb2312c222801f03e20894016816513da09dc25884b51c4200ea016ca39001600a40e48009145e19642228039146e091401a8cd5152a088c2168e2108c200ec258891a8053002c5148009039216ac37b8a2d145e1e344c88a2a804b28b451481c90b561bdc517878d132228aa005c009147228bc0058a35094200b45158029147200941ee83df0016071c51a4029946626a41d78463050e0a0c023820f003600a402c839f065e1ebc02680730d4a10c2014ca290ef628cc02783af1472122c28583b10dea280c1de80d10051016651485ab14720ec437a8a0301a21f740f44049945216ac51c86f5140601ec23e4025946e002c51a84a1091623ec17982c7091e1a3c515802d145e0aec0048a39145216ac22486f514060a7432c80d10fee10b4231807b0092002c51a84a1091628e40168009145628a451786f501a210b4231807b0cb21114501877b0b560bcc24784b5033e009402c800b05fa28d202cc47d0d5a060442c871b03821ebc19781a70cae0e22024c6cd089e076c4ab89550cae016451485ab14061f7425a8a3505e601840bf80490162225c0bc82b7056a0694116878680c328e42228061016a1bb202cc47d0eea21641f0818f097201643c24025833e002c51a84a1091628e40168009145628a451786f501a210b4231807b0cb211142d58a030fba0ec408e80250f5e0bf423e86ad10b21c6c0e04061946a0bcc2508a390876134c05e83a10716043c1a7807e809728d4105820707160d3a016ca2f001628d415d82f3094228dc0048a39145228b451583b10cbe12dc24583cd07ba0f7c01681b5146500b6516878d0c86260c2e08ae50faa1492005ca3900c628cc515803900c628cc00582f3147212845178a370012091424583dd07be06d2005c303145628b4517878d0c86197c00582d70b8a1b0c0048a370892046451485ab0ef602140f1817d00c628cc0a080970cf60914466802d079a2ae4558804b120628e4519845f05ae0ebc51488cd1572122c558849903b6052416780d3113e04b4030850d048e097408985d28097052445d8434805b28e449d802d02dd002e1818063147228cc0388a2b145e28b400483af00be082c51b82451b522f0c00581bf07ca14cc6b983511c42012c66a8901063a29fc64c823f0f3200245168bc307ca317c0df831d19aa29fc29f8a370982384c6dd8a291896204c656823714ca299c17f80a7044e140403b4097946e28e44c583d308d22ae410940859452143c47c85d2809728bc51b8009048a28e41a88063146601c41d7805f1456112408c8a29119a02d4409804b02d6025c1e684d1158201bc042807d02f606444de818701a60d840be83450b9d025e51983af147228dc55c85790196084c04b87eb03022204341807d0321012e5148a37102628e41a881190cbe23343e3842d02060f341ee816f009612bc440848900fa27c40c881571379029e5528d5d1329012e51c87eb146610b421883df09a216b40258585055e227203bc75d114201da04bca33050e0b6c27e4071946601145644063945200244668a2f146e28e40d680f50b56018c04b83cd07ba0f4c51584490ef601c405d82bb013206042b088430de6155c10a867b14421a9422786c50e3625e4053876e817728bc04b83cd14720f4c5158009146e06b42248071018a28a403180ad18c2037c5ec8e2107be0f7407a882f19aa2f0c2ef80351932027c1228dbb1b5204646258235088e075c53f823702e607c41128303095a240c05d838308c200ea04cca37035a11240388a290ef616ac466815902f203240c8811710ce0262062ca37024603fc01381ff13d625bc4b684648177240c6dd8bc30bbe326404f8c4b046a111c0eb8a7f17b208dc0b981f1044a28bc51b84c11c261d7411c8645047a063414a824d139e02ec6df80dd095a09fc1c1810a815b1dec2d5889511ae20f204bc303001228dc0d68a2b145e112403882450916128408c80df17b236a424c8495157203d4417806319aa2f0c2ef8035193201546dd8a3906a2120c7108cad13e212d40d18a7f03ba312c00f81f1044a026401d8c611306049a01dcc4b195a326451b84c11c2636ec5e18a29021609fc6df82f70472191411e818d052a09344e780bb1586372c6e68591018a0d6c28c889b012e00ea04cca3702de009c0be407194521dec2d588cd0a1e0ee42e980db02b1018e5178a370012091451485ab01ea233451c816114561dec03882f305ea198426880630092026444b4071945203d4515877b146e28bc2248a3902c200240d688cd023202b41ef806304d205fc0248071112d02b61818a371452002446681ad0b5603d45158a2f048a037c0828a3902c210b4230845705ae122c24c8495089204643bd83c30496120c4f88a2101f214343fa80ad0ba6) (ReplayFast.packedGroup 6 0xbc51c8059001a28b436e83dd02c2118c2188a2b1452004c5018783003900be51a856b13ae233441b81ff0081007651c8a2d02c201640e48879009e16b43b2819f0ec207ac4008511112e056c1318653124227c4054400d803600c400d8a29140628ac312878300b228e400e844b0626144402f8059000628e433083dd07be16b401784d1001a021c3e6401d9406006c00e405f82d610a40b4870e803b01642d8805f086228ac51c846305ae000c517801c80bf28e402c84a1039205ac0b4826305ea247a02ec3690005006e02d8059145228ac3c18a39000628dc0ef83c7087e006c28d8835145a002c4e1869f139605ac0b4819d0296263c26c892902fa2694049405b80b20f344d086dd0cc2002a02cc003147628e451487790dd6017451d86eb0006278c51c813507d228dc138805900b628b402f8a3b0dd604d402c805b145a000c4f183e9146e28e4514812903f9017e041815d079621ca02eca35025e0f344858909105e142c0af8a2d00162ab4517405b94521de444c854d0156269a02cc003147604d4514813b0aa228ec0018a390e5617342ad83cd11f605fc092405592ea2b32026c8a10a66298a025c3cd1231006e00d8a38807b1acc30340298a1e1cd200eca2d0cbe1b7c3c6803d145a190c39988bc802b1e0c56e400b803a002c51a8a2b002a00a4517400b800628d400e8837145223342b58a2d1472002c026804b006228dc21f83c70bde072c517864307fe28bc51a829105161c0c383859701de09ec1fa4031806228ba026ca29145a007451c8a2b0f0628d4466856b01ce143c51787350c8600c451b83c70bde1a7c15c4031946a28ac00a8003106e00c2005ca39000628cc3ec8a29146a00744668a2d1306237c2b58a2b0f060aa451781a10c860964451800b02ce1c9c29c8199146d002e516801d146628ac5148a35119a260c00187d911be15ac3c182a9009601340058a36809b28ac4c18003146a20dc51488cd13ae288c4ad85890c7204843d9404b906a000a00eca89146a28e400e816902d629f2023c63912b61aec3264043807608ba01ec95b0c6d00ee515850f0e4500d65148783000628cc46f87d90a1e1d1c07485710cca163407580b9139100ce136840f04d500960018a3b13c628a438b88a3052d007651d80031472181452a812e80370f1c29c40098c4a275c51c87c50202090432c4003947228a40018a3b003a28cc1d780250066118c02385d900be0a1c51789e5006a002409a86f5000e1eec47d83ef0c9e01e400d8a2b0ef601644d38083015604c43b5403585fa0092019c025003a28cc0018a3b145a04e2012c01d146628d44178a35000628ec5148a2d145e279437a878d006a28bc51a8003147600cc5018024806b28ac3bd810d132207cc2d385a30fde0a5c00389c5083d009651a8003147628bc0128007137e279401a8820804b000c51d8a3513ca28a44e286e5006a233407e8025145500d651c801d1466000c51d89fd0d6604cc30285548067000c51d89e5003a28cc01980031476271437281330d1100ce00384fb09860c1c4fe401d945200740018a3b0066280c517805b000e041c42c885712fa28aa019c033145e28ac01a80bf146900d601a8007089228a43bd83a7000628ec37a806714720fbc3f7803b13fe27e40f38a05153205fc28680af036604f4165805d10be216a01dca3b0fe21fba019c0031476007451786f5145a1e345148033146a0bbc1be8375132228aa019ca2d0f1a28ec514802d121619ac0198a3b145a0a045154033800e1de44e2892503e61b22016ca2d0f1a28ec37a8a39145200b43f78a37000e10fc3bc89c50d922424357881e805b21244238940804b050c014401d803a28b40128007006900960018a3b145e1bd44f2802505fa28d2012ca3b02661eaa00ec2fd146a00745148a35004a000c5158895005228ba00ec007003900a651a8a3b138a0a641448296804b000c51d89c5147204cc29b86b30c0a29542aa89e5145d00760018a3b137e23ec09986c9145d002601a8a2d000628ec09a8008802b28a446682a28013000c51d8a290c1a1de445a80ab01ad000e0018769145628e4001843f078e00245148a2d145e005437b81c90d3e16ac3bd8aaa802b28e40018a2f145a002451485f30761002e0128a2f147217cc5148a2d0761000e0048dbb1786177c51c8a29146e384c260800b0dee073c0e681c919aa28bc65685ab005200d464c809f00aa005451a8dab087a007400a8a35001628e40e6800307ba071a00eca331ae6010c299836d0f96201c53f823f0f32089c515877b107a312c6308235046e1c9400e8a6703e214043ae88a10472298c0348331005a0f4c2408e21058100763ac88e90039000e01d8a39001600a451481c9001228bc5158659088a10ec6258cd51786177c01a8c99013e16ac37b877b107a31841e2818514fe005451a843d05e636ac6568a370982384c6dd89e511f6280c068891d0fee088c456842d17b2007c5138e21004e07c40eb804908c21414112875d0722004411c8a21046609fc32280031b7e01a402589cf036e093428c80328077005451a800b039a071c00a8a3500162a54179848d04da195c1978218805b0bc43504015805200ec0058a39039a00b400a83dd038d00565e185df001607240148035193201546568009146e28bc51580df0346)))) (q (q (ReplayFast.packedGroup 6 0x28e45198039145500161818cd50012000c000882f14661f6451789ef000e24443b48e130a5e38840068005000628a40008a2f042227bc4178a330fb228e43b48009000e16ac4668837035a068451581050ef6112400a897d0d2600440018a29042227bc004800701320f34341870d037205fc53a833d047500460bc8a010192185c2e9813f00260444060804b026d00166ee8aa31b5232b45ec8bc30bbe002464c809f18c20f142238a7f03ae001c2608a291896001400f81f1028e1394322823d031a0a5412689cf122621d413f80110a0203cc0e240138012001c0018a2912ce288c0be84ef105603c2006c003105e28cc3ec89ef0012001c4888a29042228e42cf8075001a28a40018a3300ea1604476821113de1f640048007106e0a940d088e50efa221408884110c7623fc34188f30b961684293816313f61242006ca05042e06cc1bd80b3015e038407184d103721964258833d096a28ac15884d304d61dec0d886a507c628fc3a1819f11fa1a0c0cd8693035e185a005c009000e000c01589308003003451a82f9147228a45518a2f0dea03440098a2f146a2a8c00684a105f20df400187d9076600ac0058019000228aa00cc0491455004e519801308c606d41ee84408017000c42789e3146a28a4186857f00fa0064441400194722a8c501800b1452152417c8013036a00041ee81790a1624e200cc355063d003e0208a28801b28d417c84a1001a28d451c837d07ba0f7c1bc400d8e1a06e40e68a3506fa000c19981950959002e51480ab0b5607ba004c0090156002c51a800d001202ac0078216801b28ec0f989c5000628ec4f18a290b46169c14b841e80170024055800f143100260068003001228ec00c80fb146e28e441d89e30dd627141ea867d0036002c097890b146600b4517401b801e02fa00cca35001e02fa004c009145a00640058a290ef225d45568a2e801300243b48a36801328bc5148019146a188c36f89d70ad6003c3bc8a2b0c4a002406c850f060604f200ccaa3001f000c0078a35001a28cc00e800f1452006c51b80190ed2002c02a8a2e803b28ec0158025145d006e001800f146a28a42b589d700321de41ff80e4803328b400c8769146d00660018a29001e28d44eb87790ad603943118a2e802b28a42248158801f003c51485aa801f0bf4515800f0bc228ba007ca2d003a28b44d78a2b14720674516800d1466000c46f87d9145228dc51789ef11461b7c22489c9001e005439089d30f2200643c4815902c621341c7400f800609945168a39001e006c516400f801e088c4c9816504c6194c0198254803b000c51c8a2914760994375816c801f00345198a290006228c515844913921e0c46f87d91472003c0ac829b0d7a213447e8699085a04440be81670289006e0068a331452000c4518a2b0892272451c819d0f06237c1e683d30222003c0ac829b109a1a6435c817d006a03b431a844304a5003600d800d00b209bc516801b105e1ff451a401b8036000c04a80a5016e0074014806d145d00a6001801b147221e40cf8a2f13de075200eca29001a007401b8a2e803b006c514800d000628e45168463145e27bc36f87310af60834051401b945628a42d58779001a28e400d8a35007228b432f8a97145d006e0068a2b0036197c51487790b562a5c517401b80b228ac51c819d145216ac5168769003628dc5178a3900b20f4c1e68a2d009e28ac51485ab0ef2003400189ef0dbe0834279801d049616cc14f8905008500765148a2d147200341068003114627bc02c83d3079a013c2318a2b0c6225f43b581d103521f5c14f8905081200ec339401b80b228ac51c819d00261f941318a390a1628ac5148779001a01643b484630cb21ad451b80cb0dd20c6c18b87470d060802006c01b146a20bc516800d0006025405280b700da28ba006c01b146a20bc5168a2b0016197c514856b0f0628bc556878d01560ea447780291452006c51a8a3900b200344178a2d00060ea40058a2b0cbe1e0c5178aad015623bc4d5878d13de190c1ff83630ad60074036828b146e0acc2cb811f057d00a635f88b10509007600d800d146a20bc516801d1456197c514856b0f06000c0c189d70052078435d80470b8605d44b686170a2209f40aa80cf08ce26040f14029946a275c02c8003145205f4145865d0f8a0c44274401d9456197c51a8a290f06000c51c844b087e20040f084dd146e14340be818313ae09f432e401b8ffa00365158a39001a00a45018a2b00b228e40018a29033a007451687690026118c51b80310896013c00d8a2f13de15ec22486df0e621c8424d875108520594032800104a900a651a8901145d006e51c80310896016400e8a2d0ed228dc2318013145606745008ad314521e0c0018a2f13de228c00d850f0e8e00a401d84c902ce2c3c07586d5032e1f5c02d8052803728bc36f8a290006228c4f78a39089628dc515867b00361d440dd86930d6e160c2b1401b946e28ac2248a29000628e42258059033a0194000801a80b70f8420440418142046a018c059147200745168463140610c40b28653094220bc00982630cb20f743528073089a0ccc001401d801a0074515402f9456000c514805d10ba1aec3eb828e803b1784517401b85f206d2006ca2914561e0c02c80031472016c00d800d145a077c0b085ab09e6) (q (ReplayFast.packedGroup 5 0x240b0802313fa22e4460828d075228b40b381c9000606c4009800b0cf6007451a89bf0cba23ec4f18a2d1456288c08181f9030e09d4010891910fe006c268401d803a28b43cd8a2e803b005c3bd8a2d1456061c13a86bb003a24ca00fc161004627f445c8011146a0a341d480b5145a28ac0b38007000628a433d8017003e204440784f6802b025400a401f82c228b40b380c30206112c2d88a2b0d7618e40c3816b146a072400f81d10ef6185c3f68511004a28240dc8579123227c40108abd121e1c62012c16b08561344063806f008a09840bd803f0579007e51686bb030e00740f14017946a288c04684af14121f4400b8488803b0794142891900a2134416a806f04c1002e514877b0015006e0ed806f1065004e51688031022203c27b81d312cd004617e8000801f001c33d800314522544524873c8017026c00740078012001a000c303000228ac496800b127a28a43bd835d002228ac4968a290ef624f40018a3907a60024003898b08ba11ac3b480cb002628e45148a2f0dea03445514013946a11444df870103fe288c1c388cd14090046516878d145d002e51c8823000300240038001145a28a440983030022004c0058009000e28d44df845111f600040118a2d1472000c5148a2b0cbe0ea4502836f036602cc0578a230356134401080ca8027002c0048007002228d44df88fb0006278c0008a2d140600541ec86fd0dfe000c00480070cf621743eb86a3145228ac3bd802e80232a8c0058001145a28a451783b11455002e1818003002628d42978da91452002400080231472281c1d4800b145a38845178cad0f1a00440008a2d002628a400480070036204a008cddd140a0dbc195837b016602bc26880090372008c51c850b19322f0c1f2872519aa177c04f844714fe070c3cc8d730a66001c2608003145228ac0b8877b0436185456381f1002208741018e13092a1394322823d031a0a5412689cf122621d4026833d096a140422a806b040d006e5148a2d0012008c50380198012001c00a867b146a000c41b8a29119a28bc3c689ef06c628ac3bd865f0892185401783cd0d06282430b86bb1445005651a8003106e28a44668009000e029405b808c802728a40048001004628e45038a2d06fa128447b80b3015e247c37b8a2f0f1a2644515401194720f1c07b400b800228b40018009000e10cc5174005800628d40048007130627dc14587d91452233444a808d099a25643fc87c50b7a158431f88031359000600480070002003400288fb137e114449e800313c628e45148a2b0ef600e403d800b0ed22a8c0b78a2f0422009c3498701011a0e1c1818a04801b) (ReplayFast.packedGroup 4 0x20dc51682fd002a28a4409867b001628e422585ab0b620062005ca2b0cbe29340038a2910260bf451c800d016a0dc40e48003035607dc4df80168013003451c8824800b293417e8015147228a400680b506e20014003800300ae07240048a330046237c0b0824b0b5628ac0ec85f9020a0f5c3b08a0300220f34005800308d626bc002800700ae0fcc1d582c50ca227c4003867b1456000c3ec88df106e28a4275894b001e07fc30d819f0efa28bc2b6857f02b1002e481800a802328e40b083d70392092c0ec821d085a1254230800a801b0bf451a40058606001c5158005089228ba002c005002228d4514800d0006004c4e48211145d004e5448000801708a405a8438800b28a40038a2d102628ac516865f000e004451c80010012008c4fe80150cf622e445f8a2d145228d405a8371000a0724001800b13fa28d44df85071041002e00b80c30206183c3e383cd004100160088a39000200240b4816b02c20a4c01189fd002a28e4000816902d60a4c0048161004627f445c8011146a0a341d48a2d1456059c0038003145200145168a2b000e28a43a2877a800b19ec00589e311f626fc32e8a230206061c010844b019616c4268887f000a006a005ca39000200240e4816902d60a4c00f8a29000e28e40008a2b002228d40b4816b0526))) (q (ReplayFast.packedGroup 3 0x34009800f0a3a0052000c001145d0026004800a802b002406a40138012022a008c0090725003600482cc800f002400640038012097a000c0070006000405f8a34800f002400380030f49003e04480910b6e0d4a000c007000203ea005c00b147500364208a3a801728e4517800d0012151c00783cd00160e1401e8538801f28dc00683ef145d0036004800b14061d843ab874d01021f22005c00301f6001a004ca4d000100165178005140602741d380090f6e0fbc51a4009800a280c37a8a4d146e2794004830506021a34352843f04cd00261c28696800b293451d400180020c0c5448005001229340038003001a) (q (ReplayFast.packedGroup 1 0x2451a8007000600140088a3680130e040004007801a28ba002c005145a28ac00780090cbe000c003800b145d003e1b58000800b00040028a388017) (ReplayFast.packedGroup 0 0xc52c80008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000001000080000000000000004000000088024000060100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000001000080000000000000004000000088024000060100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000001000080000000000000004000000088024000060100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 53, 54, 74, 77, 87, 91, 122, 187, 204, 231, 234] 0x48000001000080000000000000004000000088024000060100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j7.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
