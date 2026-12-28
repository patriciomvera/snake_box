import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3646a855)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de33c6584f)) (.fork (leaf 0x2022043c841) (leaf 0x120810))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4768d1)) (.fork (leaf 0x15e2ac5382f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422744a81d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d439855) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762b45588b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x1b22e44c889) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x6a054)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b448831) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a232463889)) (.fork (leaf 0x1e61d439853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15229c52889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c66891)) (.fork (leaf 0x11e23445883) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2ec5689d) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021e43b859) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1b627c4d88b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x15222414809)) (.fork (leaf 0x17e2f45d83b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x16224447889) (leaf 0x12681c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e62dc59893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e6394718a3)) (.fork (leaf 0x1822844e899) (leaf 0x110619430))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x18e31461883) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x10416f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1aa2744c895) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1722dc53897) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x18624c41803) (leaf 0x121892))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1de2fc5782f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ba36c6689d)) (.fork (leaf 0x17a2744a81d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da3446688d)) (.fork (leaf 0xf21dc33837) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2c4568a5) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235464859)) (.fork (leaf 0x1b62744d893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762d459833) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023846c8a1)) (.fork (leaf 0x1c22844f89d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ce31c53867)) (.fork (leaf 0x1d22c454889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1422644b889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e234467851)) (.fork (leaf 0x19a2444688b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc54831) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2b44e83d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c6384f)) (.fork (leaf 0x1021fc3783f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ba2744d895) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xea1541a815)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ea35469895)) (.fork (leaf 0x340580a012223846010) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722d459835) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1c629c51883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x17a2ec568ab)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16a2744a893) (leaf 0x128820))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2944a835) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c4784f)) (.fork (leaf 0x12622c41803) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1de2bc5582f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x130830))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x15a29416825)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d42a835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x17a2b4558a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23646b899)) (.fork (leaf 0x17627c4e89b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x2102202402803004)) (.fork (leaf 0x1f22e45b899) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ae35469853)) (.fork (leaf 0x15e2444788b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232462889)) (.fork (leaf 0xe618c29833) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1622a452889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x19626c45883) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14227c4d897) (leaf 0x106605262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822f45689d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be344678cb)) (.fork (leaf 0x1021f43a86d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3345686d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1b62ec4d893) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xda1341680d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1a224446889) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3643c85d0b61682cc51032) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da394718c5)) (.fork (leaf 0x14e29451883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1c631c61883) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 121, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be3646b897)) (.fork (leaf 0x13e2644b893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19224444809) (leaf 0xced96242))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822f45d89d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1dc39837) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1da2c45682d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1762744d81b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x14620c11803)) (.fork (leaf 0x3703e0600b916c2d04c038) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635c69893)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c4c821) (leaf 0x134838))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x2023045e8a1) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 92 [91, 90, 96, 76, 124, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762bc568ab) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1722644a889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x87)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a233464851)) (.fork (leaf 0x15a2744888d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1822c4568a9) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xee1cc33863)) (.fork (leaf 0x1822fc5b8af) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e32c6384f)) (.fork (leaf 0x2022043f861) (leaf 0xc758723e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1de2c45788f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ba2744d81d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762cc5589b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba3646a855)) (.fork (leaf 0x16625c49883) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2cc52835) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea394628a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1aa3144a855)) (.fork (leaf 0x16a2644a893) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2d452835) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e31c4784f)) (.fork (leaf 0x20220438841) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4748d1)) (.fork (leaf 0x17e2bc5582f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c23746d89d)) (.fork (leaf 0x1422744681d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x14227c1081f)) (.fork (leaf 0x1f62ec5583b) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1a23346584d)) (.fork (leaf 0xea1cc2a835) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1762bc5588b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13e2744d893) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x104159) (leaf 0x7506a)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d232463889)) (.fork (leaf 0x1e61dc39863) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722a453889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee35c63897)) (.fork (leaf 0x16e27c4b893) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e29c4b837) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x19623445883) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e638c59873)) (.fork (leaf 0x1822c4578ad) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1722d41c835)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da3946686d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f63746d85b)) (.fork (leaf 0x17627c4d81b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2ec5983b) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e636c69893)) (.fork (leaf 0x14224446889) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1822844e891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1da394568a5)) (.fork (leaf 0x1a631461883) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021c437851) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235c69897)) (.fork (leaf 0x1aa2d44e895) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e2dc59897) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x13224444809) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x17a2744681d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xde1ac1782b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1dc39837) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239464869)) (.fork (leaf 0x17a2c45682d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1b62744d88b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0x19e27c4788b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1822844f899) (leaf 0x10e615266))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2023045e8b9) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e334658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1b22644b889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x85)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x19a2744688b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e22c457891) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x17e27c4d897) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x20238440861)) (.fork (leaf 0x1822fc5d8af) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be3446784f)) (.fork (leaf 0x2022043f87d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c678af)) (.fork (leaf 0x17e2c45788f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f636c6985b)) (.fork (leaf 0x13a26c4681d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x16625449883) (leaf 0x12781e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2d459835) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1c62cc51883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1722dc5a8b3)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1aa2d44a893) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722dc59897) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x18622c41803) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d479873)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ba2744a88d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a23346284d)) (.fork (leaf 0xf21dc39867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1da2f4568ab) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2744d81b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15e27c4888f) (leaf 0x12589a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762d459893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023846f8d9)) (.fork (leaf 0x14227c4e891) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b234464889)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a804))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1d22a452889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c234467851)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x123816))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822c4578a9) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x17e2844f897) (leaf 0x107607262))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xba15426845)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021fc3b85f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x17e2c4578a7) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1422744d895) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba1540e815)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ba35469855)) (.fork (leaf 0x1a228448889) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722d4598a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15629c51883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1c632c61883) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e61d439863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b897)) (.fork (leaf 0x1ae2644b893) (leaf 0x129822))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678cd)) (.fork (leaf 0x19226444809) (leaf 0x122814))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17a2b44682d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b627c4d893) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12222408809)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x12223c46889) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762dc59833) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1c22844f891) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x202304588a1) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b63346588b)) (.fork (leaf 0xf21d439855) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e2b45582b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1722844c889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5d03a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e234466891)) (.fork (leaf 0x19a2b44888d) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822c456891) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x2023e440879)) (.fork (leaf 0x1822fc5789f) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6584f)) (.fork (leaf 0x2022043e879) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e2bc558a7) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b632c4d85b)) (.fork (leaf 0x17a2844e895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762cc5583b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b235462855)) (.fork (leaf 0x16626c49883) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ea2d459835) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2b4528a3) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2b4548a5) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b23544a855)) (.fork (leaf 0x13a2644a893) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2d452895) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e32c4784f)) (.fork (leaf 0x20220438861) (leaf 0x120890))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1de2fc578ab) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1422741081d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da344668cb)) (.fork (leaf 0xfa1d439835) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762bc558a3) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x72064)) (.fork (leaf 0x1822e45b899) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be35c6785f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133836))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2ec5789f) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0xee1cc31853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1622a453889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c66851)) (.fork (leaf 0x13623445883) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e638c698b3)) (.fork (leaf 0x1622bc568a9) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x105603262))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee1cc1b833)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021e43b839) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da394668ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x19222424809)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1a224447889) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62dc59833) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e639c718c3)) (.fork (leaf 0x1c22844e899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x19631461883) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10a16f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x18628c41803) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1de2bc4782f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1dc39867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1622b45288d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x1762744d88b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e635469893)) (.fork (leaf 0x15e27c4788b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x202384688a1)) (.fork (leaf 0x14227c4e821) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ea3545a895)) (.fork (leaf 0x2023045f8a1) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1d22e454889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1722644b889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c48851)) (.fork (leaf 0x15a2744688b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822c457891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3446788f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1622bc5382f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b634c6585b)) (.fork (leaf 0x13a26c4a81d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec5583b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1aa34c4a855)) (.fork (leaf 0x12e25449883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17a2d4598a5) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1662ac51883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x17e2ec578ab)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae324638c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ca2b452825) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x14622c41803) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3d479873)) (.fork (leaf 0x17e2bc5388f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1d42a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2ac5288d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23646b859)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x1722dc4c839) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b6354698c3)) (.fork (leaf 0x19e2444788b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1762d4598a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14227c4e899) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc5789f) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d232462889)) (.fork (leaf 0x1e61cc31853) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c63867)) (.fork (leaf 0x1722a452889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12a824))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023e470881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1c234467891)) (.fork (leaf 0x1962ac45883) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1622bc56831) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x20230440841)) (.fork (leaf 0x17a2d45689d) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1de344678cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2ec598ab) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x16228448889) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10f1b3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16629451883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1a632c61883) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea1cc31853) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c53867)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c63897)) (.fork (leaf 0x16e2644b893) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x17e2dc53897) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x15226444809) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746689d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc33837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17a2b45282d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f637c6e8db)) (.fork (leaf 0x17627c4d893) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1101b9) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635c69853)) (.fork (leaf 0x19e2bc4780f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1822844f891) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14227c4e89b)) (.fork (leaf 0x2023045c8a1) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e2b45588b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1b22644a889) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x5b036)) (.fork (leaf 0x1722dc5a899) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c234466891)) (.fork (leaf 0x19a2744888d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1be27c4781f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x2023c440871)) (.fork (leaf 0x1822fc5b89f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be33c6588f)) (.fork (leaf 0x2022043f841) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de33c5786f)) (.fork (leaf 0x1622bc4782f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1422744a88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235462895)) (.fork (leaf 0x1a625c49883) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2cc4a835) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x114621440))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca35462845)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1aa2644a893) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17a2d44a835) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de37c6784f)) (.fork (leaf 0x20220430841) (leaf 0xca58d240))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10615d) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ea1d439835) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1762bc5582b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c64859)) (.fork (leaf 0x13e2744d88b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x79072)) (.fork (leaf 0x1722dc54839) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ae35469893)) (.fork (leaf 0x13e2444788b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2d459893) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1be35c4f85f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2ec5783f) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0x1e61dc39853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1d22a453889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0x19623c45883) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc56891) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746689d)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822f45a89d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x104a07) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3945686d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be36c6985b)) (.fork (leaf 0x1b627c4d81b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e634c49853)) (.fork (leaf 0x16224446889) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1c22844e891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x19631c61883) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1d439863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c638a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1aa2744a815) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2cc53897) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x15224444809) (leaf 0xce595242))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ba2744681d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10915f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822f45d8ad) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xee1cc33837) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239454869)) (.fork (leaf 0x1da2c45688d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19e2bc4788b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc598a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1c22844f899) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1be35c4f897)) (.fork (leaf 0x2023045e8b1) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15e2b4558a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1422644a889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc48831) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xde1ac33863)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3446788f)) (.fork (leaf 0x2022043f879) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1de2fc588af) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x17a2744d81d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1a625449883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2cc52895) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da394628a5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10616d) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16a2744c895) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x110a1f)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x14624c41803) (leaf 0x121812))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e2bc4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2544681d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21dc39837) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c64869)) (.fork (leaf 0x1da2b45588d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x1762744d893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a899) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b635469893)) (.fork (leaf 0x19e27c4888f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846c8d1)) (.fork (leaf 0x1822844f89d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x17a2d44e895)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0x1e61cc29833) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee39c53867)) (.fork (leaf 0x1722c454889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13225c4a889) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e234467891)) (.fork (leaf 0x15a2444688b) (leaf 0x123896))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14227c4b81f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fa2f45689d) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6584f)) (.fork (leaf 0x1021fc3785f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1622bc5388f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x17a2744d895) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec5983b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1aa34c62895)) (.fork (leaf 0x1a22c448889) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16629c51883) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1622bc568ab)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19231c62889)) (.fork (leaf 0xea1cc29833) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c71867)) (.fork (leaf 0x1ce2bc53827) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be35c698c7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2dc53837) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678cd)) (.fork (leaf 0x1922a444809) (leaf 0x122894))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba3546689d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x131832))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xea1cc1a833)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x106a0b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x17627c4d88b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1322240c809)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x14224447889) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x14227c48821) (leaf 0x110619268))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1762b4558a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1b22844c889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233448851)) (.fork (leaf 0x19a2b44e88d) (leaf 0x124898))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c456891) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c6588f)) (.fork (leaf 0x2022043c861) (leaf 0xc8589310))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023c4778d1)) (.fork (leaf 0x15e2ac5388f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ba2844e895) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3646a895)) (.fork (leaf 0x1a626c49883) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722d452835) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1f63cc5d8b3)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf564c4898316a50f4e1b7835507a30c5418b8224879f0e7c48683cd927608aa1e5cb3b08ae0f2604181ee87771a7c5f5869887670ecc5a18ad507750f1607f810104510f0e5d2870a877b2b5c56384368777200452289fe8773230c463822687432cec0fc8b8d03e90e7e5a08909037a24321cec30d061208921cdc313062208921ccc2ef05ea08a21cbcfdd1fd909f613e8e3c872b09f471d438184fa38e21bdc27d1c6d09161228d5486f309146a94377848a35421adc2451a9d0d361228d4c84bf097c6a3434784be351219fc25f1a850cf612f8d408673097c69f426584ca34a219bc2651a4d0cd61328d2486670994691433184ca3482193c00b1a310c761348cc685d309a466242e584d2330a16fc26919810b6e12b8ca484c3098464a42c584c2324a131c263190d09ae1318c8484a731dc135825318d10b061358c6485272ccc149429196660a42090cb330241016659b8058856f201c5a142b395ca206c51942af86ce0d52156c69f179a1a72155c6130d390aa635186030ccd0a9e2ed85dd16a50a965a187ff148a2802151c7ff148a20ca13fc22f0a1a233c280427d9c620004719427b80de019a0b1c1630cd109de3338bc30cc909ce64e8c9f00f7145c03d8b4084cb34741188d1e84bf34ec30f8d3c84b734ac5c48d2c84ab355c31e8d58848b352411a8d4a8487342c6848b8319c108fe06e8cf48017002c6828cf50482002c13382691a0a08fc65b8cc719b2002c13482571a0a08fc6838ced19de338466a8cc504e632d2120cccb1702333211fccf5195a2dd4657400b84ee090c1348cc904ce32ec1328cab04c2326c12f8241048a095412d823f00163fac7f48c2a8017002c61c423f847e311a12dc25b18a1095612a8c5e848b09146374241848231fa12fc25f1919090e134826704ae09841318cdd19be33346638cb7197232bc6538c95190e09ec129824318ce31a46318c5701c6315213dcc770b6631ca13bc26904ce095c6788cf319c209c466c8cc7197209ce6528c9d16de327a138cce119962dec666426b84d6314c1168c5484d7090c62b4269997a08cc65f426784ae0994654425784ce09a412b8253048631e463d8c7318ce31a46318c5701be3152134c2631911099e1308c9684cb0994131825f191509961308c9884c732040018c8284c3323c1178c9084bf090412b8c7c848309141208c6c848b09541228c5c84ab096c12a8c4e84b7096c12f8fe91fce30a212fc00b186d096e11f8c4484af09041298c6a848309141208c5a848b09541228c4c84ab095412b8fe71fca309a12bc00b1869095611f8c4284a709041218c58848309141208c4a848b09141298fe51fc63092129c00b1865091611f8c40848709046248243048a3f847ef8c20848b002c6174243847e30f2120c24104863f8c7f08c228487002c6184241987e08fe59b8c3a80172ccc616400980122f04005423d80122efc005423b80122ef4005423980122eec005423780122ed4005400780122eac0054005800a2d8c0034235800a2d840034233800a2d7c0034003800a2d74003400180022d6c001423180022d64001422f80022d5c001422d80022d54001422b96722cd45a74229966e2ccc5a64227966a2ce45a5422596662cdc5a4422380162cc4004422180162cbc004421f80162cb4004421d80162ca4004421b80162c9c00442199646002a10bcb1f0015083658d800a840f2c5400541f19626002a0f6cb11001507a657c800a83c72a0c00541e19502002a0e8ca7d0015073e4e9800a839b274400541c99062001a0e3c82f000d07164168006837f20ac00341bd9052001a0ddc827000d06e64128006836f208c00341b39042001a0d8c81f000d06ae3f6800283531fac00141a78fce000a0d0c7dd0015067e3ea800a833b1f4c005419b8c66001a0c8c631000d063e3178006831318b4003417d8c52001a0b7c627000d05a6312800682cf188c003415f8c42001a0aec5f50005056e2f7800282ab17ac00141538a82001a0a7c53f000d052e29e8006829314ec00341418a72001a09ec537000d04ee29a8006827314cc00341378a62001a098c52f000d04b627d8002825713e4001412389ea000a08bc4f3000504562778006822713b4003410789d6001a07dc4e9000d03e6273800681eb139400340f389c6001a078c4e1000d03be26f800681d7137400340e9894e000a072c4a50005038e251800281bf128400140db800e127c00240d1800e127400240cd800e126c00240cb800e126400240c7800e125c00240c1800e125400240bb8006124c00040b98006124400040b78006123c00040b58006123400040b38006122c00040af8006122400040ab8012121c00540a98012121400540a58012120c00540a1801211e4005409b88de0022049c4690011024620a8008811f0e84004408d873e0022045c39d001102261558004810f0aa4002408584fa000203ec27b000101ae09d800480cb04e40024063826e0012030c1130001017e049800480bb0244002404f811e0012023c08b000901160438004804f02140024025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ba412d8d648dd3098469a834706f20cde12a8d6084c30cdc37482e51a0609841748cee8dd3345c1728cfd19ea34546858b851a110b961308ceb19d209c4131c25319a1098612982db19ad094e17286e90dd6098413186e304a51bae1398ca28dd31a8465946e398e2136c63946e19c46001c71246df9cba001472f46c99e42271c79146c196863e0c5338f848d7f2d0c7d784471f591af67e6823d1f9d0c767ea80091fad0ba616d8cdb063a1a841338cb685b70ba435e827305b51af63508cb48d6f393c40e8e5083df07bc59d46a1995a14b465746939d363abc7588ea11d463a545d78e8c8d2301c4033468989661672343c22b046608a2342c4b90cd11a0e309869a8cfb1ff44324671933a265c5a9465b8c5a2a2c21c4655914a1952018c37106ce00c42d04655915608aa329cb43038e06ec4ff46518b5a1682327c61f0a5a1c940f74305860a228c59f464d8d32059c08a822a8c932d0c5008c05140518de4838b4082cf1a540b386988c670c1c17e82288c632cfc01e8307059107e60fc8b3a8c5f2d1420083e28c5b111c5a14435886a2d1a315c5630c531f0c2de4447958a111c5a346278b82178c312c5cd0455188e0c981950449188656089d71565182e1f383eb16a117d640d89308be72d141f7814707b917c65b881da8bdf07f408f81dc8bdb0f14114803b01b117ae0ca80668bd30ec41d782248bcf0fa41f68b508bcb2d044868c05121d178e2e081370b7917861cc82c88bbf24245a045dd93fa2d0a23ec93108fa249a2edc1fd03ed01960f781f500ca17660ff82288b6f17942f38b528b6b291c5218a41148a08ac2f085e316a516ce7b38a491ed116be4a88955045506860d081cd16a516ae0eb8b6b03b5165e1ee8b448aff142c2ce457d8d7e1af45a9456f9076089a23bcb3d0f4211da299cb3d0f821b6c3c7448d8f421e2a245c94d128e08aa23bcb3d0c7215243e184a088eb1814503446f8e922d4a018c511168100be209885e805b363c6d2402b9bb2080c6ed4023805600c40118475005e2cfc245802d0afa1234001822d08ee121c2378b410aa215fc3028b4289eb2064242c93117ae24aa23ac02d005e00c4011822d090a11d2240cb3d0c721e4a23acb3f168e12442b784870902270c29984d90b0e0e3c27a852708ea2d0a2cacb45074a1004276459392222d022c5c12302aa089a2c3c81b14ea11ea2c1cb45074a160620184ec8aff2cfc41b854b10be167c2e584128af724c45ec892e8af328dc6048a3a8aef17fc2fb44fd8b5616cc2cf44ed87b62d1226ecf9704723e62242c023005a15f40178031045a13740018b3d167e11dc31c848709ee198c35286a9167e13644e387c30a9215e4115880f0aee29e427e899b134e13b42428b5311c215ea26ec4dd167915f63d08b3c8af72514498457789b2271c3e185490af208ac407857708f6045c1c784a68af304c409e85c88aef08ac209880f113220d45a184eb8bfe089a26ec02d005e2cfc01580310006008c3d08639138e126c27587c30a92266c4cf89a70b4a2d042e785cb061e11dc27b866304561aa44078485126225145a980091612137223ec13b08f915ce7b38f69149e294411545718f422cf22b7c7a1167915664db844088df12ac59f85110a1611bc3fe85590456089c35186370cc915662558b3f0a2215622b3caad17fe2aca2acc50b08de1ff411385f9045515461ab8bb106a5151e7628eda8a8b3cb411b8f2e8a733ee429c454190062d0a29fc3a5086114f65d984368a771ccc59d44a989523f0a29cc4a91f8114de5218a4116a514d6337867f0cd114ce3e18b3c8a6310e45cf84308a2f145c2e1452f8f4215242cf4519967e06c40d9885a8a2f2f242e244ff888a200c5a044fd89562cfc11587ff168513ee5848ae10f922c9227cc805168513de331817d0cc111fe0a4847f045513d64e584d9093d13ce2a2850089df181411544ed935226441aa44eb88f2126c4d4835489d311140cb843488ff2cfc23f81c510b5139e36585f689cb111421a44a395de128a271cae5088211940a4822a88ff052423f44e18d4a1aa45a944df912e2f3444a44dd94f22c92255cb3f10ba303442d44a99f7a08ec7df44a789b21272252c6e70dca089a251c61d0e51124e46f849289431e345ff879288c72cec46b846315d2119439781690455127e2de8bdb0b7d12763e185490b79126e3d085490b3912662a8859c892f185c1134495936624ba240c9910901124e46e82268923298c5a1448f913a227c5a9446f88de2cfa246c59d17b6166a245c9a913220d5a244c14f0455121e3308bef0cbd121656d8ae316a5120e40a888c8903267c4d48b4106160d5223fc1bd045511f60e4822a88f7223c606888c88f31e84236447794c62d0a1fac803158227f21c2c385014a0fd21e7c3cf168111d659f85ff044e20d43fb885c88e71f0c3c644718c162d0a237c8350fea2172236c9910aae1672234c22b0826203c44a4465924e06dc496446396762ba43944461967604a40fc445b8d721af41e644518c321a52224c819124d11064978c0b125910be0d78b3a884f2b944628926884322446048894883f2d1c5588c19155910564f189e5044d104e450889b045510365728b4688172cfc25e88a110c110161d283f388ae10c21f0c9ab136a2d4a1ecc45915ea2cea1e6c9370799) (ReplayFast.packedGroup 6 0x16a14bc45f052d0d1e2338410868b119c1a2425384a60d1a139c25319f209cc35b8d108663094c19886a119f5137626e86be901b3d947b948079ec63dca402cf431ea91fc67a18f528fdf3c441c047ed9dde3c123f5cef11e051fa67778f028fcf3b1476e47e59d8e3b6a3f1ce9d1d651f8674f8eb28fbf3a7c75a47dd86ee3a2213ece0104f91f6e701827c8e47375c6f547119baa37aa371cdd71bd91b866d68dbe8017002c6ce43798016366a1a3ccf90661094e1a3825319a50d1e6678ce6863b3f1418e43379f8a3f2a04fc09f1b090b0604f8d828017027c0058d8684c30b046b6409f8dc20cdc1bc8347013e098469b46e1858235c236fc2c11add0c767e4831c89533eec25446bf9f521afa364cfa50e4513767bf84dc872b3dec1ca43819e3e0e021bdcf1d06f5151678d85450d923c9a2a2c5451e650dde726837686b7392c1ad433f9c920cfa19ece45067909f6709827c8667384419942df9c1e0b7a162ce0b05891b066d186bd9b1a0d366bc833984aa359a198cd0f04e5095635b8255069a0ce46978d0d0661095612a8d5a8d6f33dc350cccf19c509ae631826a872f3184135431d872e0c7435e8fd2863b0c747ed4397872e1a8435e8fd08d430c747ec44dd89ba3e543608f8a89bb13747cf4395872a3e4c3608f88872b13747ce438187021b2479543818a8a3cda1bdc37b0d923ca21bdc5451e690dde1bb837b0d6e396a1bdc6df1cd10dde7358e7486b70d6c1bb86b71cb10dde36f8e6686b739ac739433f867e0d6c35b8e5686b71b7c732433f9cd639c219ec33d067e1adc72a433f8dbe398a19ece6b1cdd09f613e833d0e22388219ec6e11c5d0cce1ca83330e22387a199c6e11c590b7e1c082df0e22387216fc6e11c550b161bd82c50e22386a162c6e11c510b061608377013e34cc19f42c184aa357a139c27306b60cf41998d3084e709546ae426b85be1a8413982c504d60b0437147d993ba2d0a3ebcf8d14ee3e3a38dc9e10c021b4c2fb445988b217d2032c065167517ae11780830bd504661188151025e0462374c001107e205c3f8450786d61c6a280c22f0a0e1402341c6a30d05019e117806d00cd1a1659e87c30dd118863538684812f08bc04b808300cd17c659e8b0d0dd1176e0fe811f0be217ba2bbc2310aed16de11785ea8b6b18845a34129967604a42ed457f9482290c2db85b489f7153c2bf44f3845e13ca218c7a11679002600484fa885f2b945a38af115de10bc21842a3800a0a8a202c405168d0f6e1ed8b4484ff15a4366827e8eab167c5e885a48a87144c119875512a6150a21bc437168d12862508b3c812b08cc04a47d5886e2d1a3e9c431168d10e621c8b468e631cc459d472d8e5a2cea397c72f16751cae3958b3a800f001c3ef432986522d023e8c0010fe108e611c8a868f9b27fc5a1423b84762bfa235c005106508f611e846a8f1f1e3c59e478b8f162cf23e3c2330a851eee4878b408f73242c5a0428180020a023d7c90d168113c600184f0846f08dc4ea47ad90ca2cfa3d4c863167d1e4e118811886570cac5a0432d865a2d021d1c23707450cbe1978b408c6b08d431a4791845e019a163c2c7167d1e36116802887bb0f745a243df87be2d122fbc2310bed07ce0f98b3a83eb07d459d4279800e09e20fbc1f716750b3e1678b3e859b0b3459f42c985922cfa3c3c3e316891e165008b428f07280c5a1478190b62cfa3bfca0516851df642e8b3e8eef08f458c477390c22cfa3b7caad168d1dae5588b468ed30024592476795522d1a3b2c79116791d864fd8b428eb72acc5a34721955e2d1a262caab168d10ce2198b46888f08bc28043358f262cf2172c78d1679098e3c48b3c84832d0c53184470bb9010602084c5167d027e19a809f1a2634242e98d0a813f1c841728cf504820b9467a8721013e098c6738ccf05be1a8413982c504d61b8c1608c6116ce318a120cce119ca0904131409f9996027c66647599de6122c77a4757967a1e2c5f9878e8ea702c405682248ea31e7428a85a08e9f206c213473f897e14ba355cd890d56362a1fac3f516851cce4dd883711290aae35182aa8e530eec0b386a704551c964a7895316a51b8e3718c7485cb0b9467e46bf8d7e3eca391c6bf1f611c861728cfe84e709cc65046a18d4232c238fcb4110062684484471d90be2cfa38dcb4106de0dd459f880312211c6675082f71d451a46117830d0d211c566ec873f1bb51c4e779893d1de9021e59f82c7010e0b22388ce1705b63852386cde71bd237646ed8dcd174e3712380cea111463a8a37fc72916751bd61a98b7906b90b2e1658b3e8dd71f0c3c446e98ac61e2233ec79b0f1516a659f82cf16ca0b2a2b6c4130cfa08aa298c939126a2d4a256c8c511920fce1f98b4687232cec0fd81f686770d841c4835c864f10240a283e485d312dc42e42db8f8e2cf2138c38f072209a629585bc84cf14c45a342658c3a1a5212fc4710b55096e59f80f50226216a12bc33b127a2d02122c22d095908fe46788cb044d002e12d86e9048a097c1308d3904ca0ba416d800b04ae099c1348d191a12346c6658271047e3334685856d193d08fe6528cb9047e333468585a9195d08fe6638cb5198a336c676823f1a010b6e16d8cd5064e090c67442e9864e090c1748ced1a06002c68d46e984aa358a12dcd751ae6))) (q (q (ReplayFast.packedGroup 6 0x77258bc7191d2a39dc7404b158e562fd437f42538f821b641294b138af2206c29b8a7114652c4641a8839044d26363fc85dc86f3270c4d9855080170e5c1bc8b111aee2c3c4c6800a96230b040054b0f83063592526cf390fb23cea1cbcd2b08e234b2135c26b09820e5a50cca19149a2cfa583cf1706fe3c524c6c261013d06f64c68b40809b0134011878c836306f40d8892e8ac315842698244837306e451d4b0186d60d7a57fc55d0ac2089a57ec1c5036624a2529cb3f130e294a4e4c9c916752bee0298ae295f32ba457a843895ef07140d9893095c700cc3c640e381c6037c2de4ae18b8603bc2de4adb80f614541974ad98b9e17445a94ad796820adc562c5150bbd2afe5e88592957707140dd87b8957308ac2678626956f172c28f85c28097008c025878c956714942794a65903628fa4d4ca65168526965318609090d1c7638e81bb0ef90a7e14f828086ff26944d4837f167d26964d28b40956300dc3c6449f8a56127a557c6a30c261a5a0dcc1b91465175e2eb85d516a52ab6351861105592aae4eb876e9553187c1564a2d945a1eb2553cae5150d274659f88a113a12a8e295873480ff115c21d406980fe01a2550c6a3045504ee4938a05126204ec1154a978d4a1a62549c52b124d09ce6ec87471bb5094e29286fe8487094c1218272951f3a0474a4a579ece295c7b441839b12060c6c54a4b94962cea545c23716a52a1e1e684850882204c5434a89879a1212543c52104552a164938527044d2a0e3098a3b03221a72540c93b0a4224b23a5c74b04551cf6132861d0e7929fe6d78db694fb2cec308869d031e14ea53dcb3b0c221cc453cc18f0d3929be6ec874b1bb516be77985af1de929a60a981410f5d2976087822882d31cbc0b486fe8293164c0a485de94ab1fd43e84a53856e265a528c2a1124d293e4488c071125274659f84bd14d22742358cd890d62362a526ce3f09f23902525c523125a054c3974a49926204ec49345f98bf217da39ec0f10d391cde39b873c945b2f1c3d4490d96761ce44864a2b8bee089a39ec73d16a528a67758efe8d3f0454079869e80d301a43c84a199c7e0a2c7204a17845e089250ac4010f0d284602a883285430a841404a05901e24c40e28896940727ec500c3cd125927fe209822b13fb203c44b49fb97b2148c4e349f986d60d5207cc66101f2199a4facf4f13e73d7c7b749ef871e1bd212bc257045127b626e839509521b2419b85390639277607981130b7d275639d822a93a736dc6e6485790ae2d124e8c71d18021dca4e7c4d90b0d273609d852308b22cea244c52b125a119424485c29397144c48949c98e76148c39749bd938226f24e3c3cd0456203c49849bd8a5613642de49b9967e12ec38e894f02262f3c2d149b18a12111a4d7c5dd03121dfa258c4b1048926ae59d86110e721cc24d3c19b02de1cc24cec5c717ae17024cdc803132f1df407d87ac932712ec2e685a2931b0f3411587fd0f7525f62e585210b8525e6222843292db2d044018ad50bbd25ae59f84bf14c61df24adc527088d25664cf84bf12af14543d5859c92ab133434c81070b81254e5a0822b079a144c3dd4951967618742958aef0dfd253e08980fb0b3d22c645888ad16a525362e5850f0b4121ce5a1885f10e5251e5a1860914ce1e0a4a2cb4115aa1c7a018c36f0b9600c24a0c79b090124fe05180a7044924963cd88b50f29247e53b83de85170adc1458b408ff729dc204888c8dd31fec3744915967e0fbc01f82c6922307cc5c581f4921f089c47c8244921b1854398490b8f3618e43ca490994ee0f7a2c0c1450b0120a63ec88e68e8b104c3a28828920f2b045a3862d032e10d2482c26317e21e3a481ca7504c912d625a824491f31914321822691cf191c1ee48e3828e0892469c57f10be12e43aa48bf96862d4c29b8a5b0f0920263f988090fa122f63db87c90a6d22ee2f185c10226217a45cc88d112206cc32648b58c8218fc11348ab896e091209fc11d027e1e4a445cb410a1a2b5444048878272052c2e148838c7e15da440cb411006208243fc5110b96168243ec563131614442e587a10b4121ee11584131022225a439cb430efe1e0c3ff88698c0e08aa0dfc783037e1772432c9d913b6089a431c7f70fa115b62b68b3e90c314ec5f6872e90b7276442d4623844a188c08c485f948a291c115485d814e20ba42dc7f90dd1215e1ee8b950f0d09be12c826f16a121363db87970941211e1438280906700cc05381430f1920c65a38445034a10d2274c4e9168d0eb63e08b3a875706bc0d6822483030eb41d5822482ff05fc0c08228905f00d40ab878c905b156c223482b93be27841134829891e1d04209482793be209640a87d09047208c4c6837f1681208e4c98b3e8357069c0d58a3290432d044c385de903f2cf431c879b0ec91b0659e86450ad6098a35fc8b905ee2cfa35ece7d1d210cf673e8e96858b0b1419e46b79bbe37d2350cddf1bf50d361a68dc88d0f36cc6e4467d9b66373a12ac2551b01139e6b48d8088cf09546bd445f9ad235ea1a6c34d0d8236d21a6c34d0d7a369a1a6c339069a364219cc255067235f213dc22f00260e6c13d4255866209546b54411967a056433e4029845a014c0144307860e22a445982fd0d0d09d632189db0462186430084e6824b09d4092405b84ea) (ReplayFast.packedGroup 6 0x315603b81d498a720044f64c51879a08ac409893086db0db45a84c4f86ce0d72626c7cb04c9168e28885cb0b452ca65a18ac110be2ca45d58605164d2e9e4e0849e8e47010c59f46e38e461b8c6ec8ddb1ba237145d38dc29897261c46689809893167c09e859c83d317740f4878496bb18b45608bd49643044c07985c4917b2cfc3058b20900b22f445d47f1968614dc5a98acb0f990e061c08804867f0e043f842df85be0cfa135c26b1b2d286604f8d98900b2d74402437796ba3d421adc35b14320ddc7454c4786b63a1a57ac35b1d090dee787837a82c713040b1445d95ea117459d4c27818e309a0c0c01503012ca65948b428abb2304286855c9873233461c4b6787de2d9a3eecb3d0f861f72313c0c70c4d2bee04c8afa969f20d45a74c458a921edc2e785c08dd3276437445818b022d12621c9411679209e46e882698831b34286882c909b213459e43e394ee0f8a13dc00d04f5307e0288c1e969b23642ae4a4d915218cc4598a4c957f2d345a0425384a62cea0e2c1bb1682071455f8aba920b241459e45fd8d9617f431f85f690b7232c42d4b338c5a2a3421a429185160a42147c28b16660a3a146c28b16660a32273c39709cd2c5658a8b3a987f2b943ad472195d21c8261ec281044930ee5a385e9086530e65868ba4986f17a41404c3590062cfa555cb47118a2b94555441f95ca107a14fc3a7053d30ce786837a9863136434a4c27984e2d0a617c8c70a4e11020c0c181053d30b626b88b8985712fc26082c6985323145a34c2790be181c3e646018c0217da279c50b09e53096353869a98470e3c1af496b900625aa36fc6df0fe1308673c8e80983f02640a18ae2860b0c041828b5086830d043898b40804f009c02281d8983320fc4208c0c85270a2c1494b5f9df615165af8f0b0a8924463d08c0081032194324405f803e006459d85d90102244202ec9111675013e027805f03b1011e023805d03b130562d08bc30b452a863538aa0981b1b6436b82269813064411543419de60d0477a4c0185ca2fec3c543059d420c1475143019d463a841808bfd8e022cfa5d7cea1175e3a8a2b7c83d0add27f64d989fc97f326ec2de4be993762f764c5898093632cf41318bdd0ec91cbe3978be90e591b1e363852913612fd659d8dc30e2a2fbe6e68de293eb2d744fa4ac5958a2d022ecc1fd0bb12fb6185844508751a5e3098a750d2e2fcc34d4be3968618142ee4bd5968e115c0cb843697a72cec57081690911128e2518b3a97a3235446c8226979f00d4163470d9bd21c346e18dcc8d3f1a7c1154bcd90be28ea2dacae50b692f1e26b8bc18c7629be259824484e709cc537822a975b264425f859e84a30944239c4731679063659f82cb175a0b220c5c18b031a2d423cfcb5d1e9d035e3cf8a5f0eed034e06b80d303a92efe5d6832c977b14441154bbb8ad615a41134bb78a5a249a5dacb3d0ad62ea255ac9b3124d13e65748ab485170a2c27c8b3e891b2cf445a848c975302d40578ba916792ece3e086fe97432e845a14bb1947a2fac51b4bab96862b044eb8ba096fb2df459e4ba98f3622d43c54ba58d9e2b1c55a4ba18f9a2f943bf4b9d8db62b9c55a45e18bc22cfa5cac8190fa12e4e4d9858696e72cec0fb8b7303e52e3e08e824b03a92e3659f837d12292e2e41d886297132cf4367879b0ead2e1612881d4856729d415945f5936617d25c1c63908e52dde5bb8b3c970314a447c4479897e11e25bec7bf0d812dee4eb8ae515692dde3df881e96eb3a347558ead0e0239e435e4b7186d60c3c1aa495b8f5a265c0e2822a8abb15744ad4a9795ce1d9a3dec7bd152d18962e5862496df17045ea85c480d7075403581d885132cfc14482ce96db13642e04b6b820604145a84b6796861824533866092171f0c4854b6594ce0f7a418cb4716ca0ec441885e896cb2d1c22287d50872068c1cd4831873620c25b1c837167d0e761ce89f896c3157c32084d511552c1e222832888e7158c2394a4d846a08aa4f6cb41157e1ee23f7cb3d0aae2c343ab47dd8a920cd23ebc7d713d91b7e58387ee8a8b2c1c2a24397872e1b7a162ca1905890cfe50c833e86b728641ad42c194321f72135c397058109861cb826084ab09ac1cb8254813f0e5c04f434d872e09ac1a6446784d60e5c2334331872e09ac1984243872e09ac12146e180161b8226ec7d709b90e563eb8394900b293440247f1949a1fc21bdcb0706f50e065838f1307012d7e5268f3e96bb29347a04b5b8a9e154c113413382661e4a375c6eb16792d660158de68c4f032c26686269693188425c86a716912d5e115885f102228e20d5c6d70db21efc30e81ab044e23e4074826496ab29dc2764b4f902e29525a6c7b918021eba555cac115552d2e3348b4997ca198a183cea1060e3a8a59ccb450812055c2764ac593162b1259bc4d914ea22321d0c2db0f7e2cec0cb83a080772cfc17a803b05992cd65a386db15d21d9a598c52312552cbe68585d31a112cb6665854d19992cae238860903b91e2608581090c1514ce59e86db167a14cc3e08bf10f112ca64eb885f0f052c9e400822a964b12cc3d58660867309ac1cb83390d5600b2591c3dd176e0f7a590c2c9163f0bc41798b50963b2104192c9b313010ade15b832500f6177a03cc07700f2177a58dc4c7095e091258cc07303fe)) (q (ReplayFast.packedGroup 6 0xdfc4c583549aa314a46314d4388ce350a6a7c3cd0a2217926a6c8c11405352e1bf898b06ad20963fc88249a5714546954d498a4e31826a3c6df100d35160d18792992723146494d438d5600b24e2c9c50ed12ace0fd81f8824f142c559411b824e046a6a0c8030bbd34fe5a1880119e534f66298bbc9a771fe42ef4133823a04ca5e5c7c31a2516ee2dd8a868b8f034406686250b8e2f2c55b42119bb208446ed46278c4a189c2668bd70b8d34e642f8a3d0af2204430a822a9a6f217c2bc4793823a1e4a69ac0ef020e1a62699c6150af125e65a3830b12f13466119822a80931d5426082151a321682011c02300913406077859a99ff1fe45624cd3915208aa596c73d04551cee40d8b2c8e6f1cec39c8737114e08aa596c9c10d9314ac5778c608a731b2429c47e599fe34043f2433999a62cb419c47d79a021f5a3f3ccff0fcd151e67f854684ab2cb412a434d965a334c1a64467965a119a121cb2d048500b6669802c8dc3334c370400b99a6002c6d68dc08953340425445399a0214e2698ccff1d8134be6698daa9a5b334c6d444c399fe3b0a021c4c3167e010c16744c3933e130c2ce4d2b933e25b2694c4d511191b1e5ad86c69a4f206c51e404980921e32692cb4708722e8c2194d2395e231825bfc35516fe0d72021c37f008534863098a471981347e01483d09a3b06643ab4d1b806e0b1a4eac73913a934661bf82c6805300dc05880289a2f00dc6574d158ea60d4a689c549138225f455c4d11967e0dbc48a4d0f832e0eb4131415d96822d0c4018155044e08fc091888082ab05540ae85dc9a1b33446214d0b9bca36bc3434cad995a342656080771681341e668890a8d431a8416f4d058c3e1a5245cc5e3117133364018ccc8237046c3c94d03975e3a32680cfb515e23eda67fceb719fe3adc4648eb899ff2d041878eb8978b374c38642158b422f142d24211842a08441144cd5968223044c587ae99a7367c0cc8da096b32d141f788568dbb2cec6e28dd116b1066659e86dd03322cea643c7d9190d0dc61b88cd5167d0dc65a0835d06e2334a2f0c0d10196204c5d8885f168500f601e85e099fb1e7c7af4cfb907e21041134cf989820b1a67bc3d50b252f3e1be8bce99e72d0c522877e91c705344714cf18d6e0b12677c0230319010e021859c978f15544208bc6838f2d0c5228ba0836706cc0e38bb0840b37641028dda839336bc0158db717dd06de0db81c9176133b61258b1899d7204c5d881c9090933a61c7809d06ad339e1f883de9997155c66547d1844e2f443e84ce586320d4a671c99106fe0d72198cb2d0661337e6dc8dcd1945337626c89c11131336e4dd889899b32bd474c4cd79682267c6694cd596820d744d08cd38a2a18da668c6cb0d9a089a667cb410c6e304c3dc4331965e0cc2666cb41130e164a665c7a105c933262958932998f0fbc1ef4cc580f601dc3dc4cc3806e13045a54cc19472302c51d4cbf88e2177265ec15102ae0f421b2c38906ca0d5a65dc14d028e0f4265cc6050c91254659d87cb12a10db65a383a517a90d8e1b1836c996f2cf43ce8756996b2cf436787568c673a843198ea299670b7c6f18df894333a845268ea28e831d0431a42df94320b7a162ca1905890cce50c83328fb728643ed427d943209f25f4c54b17d132c62a589911301224626d805513762242657c0b100a21e3245cc9bb11711c6e30b871a89f3235c27c49f5933e12fc2ce47e59d023a6c34987df1d861f9476b87e91dd61b7c77f8807186627d43eb4a7f968e2c3446b87668f2b15243ce87948e2b379c386871514fd32b63168ac303a932ae26984b4984b13446124ca987b2115c51a4ca795de14a46304c9d87e2192264ccc9d1836326253ecb3b14fa2f6453d4c2d908230b20b3c4d90f86059a652cea111663a8a651c02b1bc532861f88760981303e46048666826324ec098892e937b1f2c4de4c9f888608f264ec8ff11f61d8264dc84109ae223264cc8ff11f617721f8c3f113522cfa5bbca33183628d24a0c6c3167a1efc5bb8be11281325e26888b3111d325649d813112591cd63e5861d0e69324e5608b7a99232d1450a8b910b29323e3cb87a316a521b626886a70d311936436864c977b2ef45a04c8d8d4a1aa41f04c8b80e60362644c3cd18a2148c2204c878c7a165a642c5270b79320e58684a516f532065a083cf0a2231425decbbd079d314e5a0893718a531fe10081fb16a131f630f81f6978714742804b998da61b5411340c5818a030c16645a38b462f0c43f4a199c0e1ec4702409f9432027c2a98d7e813f027c6cb45539b12362c5cc8d76896b154c25a4c7b905628aa63cc30b13f131de5a18609100631d63b08c7398361772638ca471682217c28883ce98df041c11543a994ee13b2099c193075204ca5cdc077049607545cd81d28ee72cfc3b98bc50f5931b62958ae086e70d7c1b9836516a11b4659e87bf0c8e098a14ec29d050114fe36186cf0da22cec5a38457061614fa635c83d096131a65a3839b12f128561d28a1495f7053457d4c6796861f34601878298cb156c2af822698c7142c2234c61924e30444944095938626cc1ae404f92f60d52023c2290bb201d4013c047009e009c04a4c5f8f5e2afc62ec371167d313626c8c4c98b71f042a485c298b31a8c62bc6050ccd1c8e12284b50e45) (ReplayFast.packedGroup 6 0x273a6bacad51ae9397e40d89c1166d39763e1864311f2319464244b589ae12d272dc8e307b935d62898d7492b705244ad85928c4f031c3134e599df60dea72bca5914821dfa45cc7c3137622e272ac09d184536d63e18db49ca7184c1e641df83ca077a728c9c31895393e6238e989c9b053c28b4e4b9036381a724c197076217a41e88e00812f06bc04b46af9676184439c86ae939724ec4e54e47882627fc2688a4e9c8b08bc2f44bd98f7e19142698264945723e4515453b97b214ea721c1470f252e2e4328b8b044d390657283d909c938fe3a98c2283130fc41f7877f0bba06244ad4e3d90be219451d49138a2224ec48947f593b21fd2099c147026537062a38d2f1b8138de47c8e37044d38ee26888b3149d38e60d784049c6f135c71ac7bf04c938ce3fc8b949c631b0c4ea870a9c5f17ec2fb4d278c5a2b04219433795ca349a18ec337063938b630e8e0a9c57136c57147ef967a1b3c3ce87ee9c532cf436187bf0669389e5868841107e378227ccb0d158213e2712cd21136e3304313897d10bd26ae69a822a8d5f14ec5ec89aa8d5b1ab43578b52977325e45dc84e49c470f041db87d29c432ee42194e1f8f3a1f7270ec24308bd386e7578d2e987b0f4461e4e1986160d9c5bf4e1787a20fca70ac0830f21139618584e49c27291c23e4da19b423b4a6c1c09d1b060d52708c44500ee0762707c3d106bd1f5e7d18d950fd61b7c40387d71ede3d7c3cf8c331dfe3b7c7754ba789b21f2c5d34db19cee36c2706c07b08d9382613a8e089c172bbc40d8b769c13216c5dd4dff9dda3bfa6d8c33d0e02146a1e5c1af07952f562b28bf6925f11145ea42ff927624ba17ccc7f05fe0be21e5cb3b04da0f2a0f9cb7303e614b42534d5d819a03045de454f8a9e3572687c3d106a51f9e30386348fb715940cc8d0e86b71f6c1ad427d84fa0d6a160c7db058112a613e82c0866f12a419b44c389861f9a6cac4c31db134be2618ed684d709ac697409f813e34ba199cdff066534b66ca8d2c85bf0b7c59d4c8391ae320a6c2c7d90b2d35f66d88b3c8f1f1e3c59e4d419a822d026a8c8c71aa12fde5fb8b3c9a5736145a048259186209266fcd7d168d2f3e5e78b3e993332645a14cab8c8a32aa50aca15168915061f78b3f07e215042554c27819a309a0c0c011030118064ed860096c334ac5a0494192822cf20b1c47102c5220e41c8b608c371b5c4ed861b1105016626d8058824311c40904bf599be2fd21a6c34d058925161b589449c0f270426c8cdd02ce178c2094dfd930e0c926fccb3b0db214a43df84a285bf371436e8cdf1bfa37e419982de9c0b13342e04b9b888a2e6a264c61b176512c626484b09c070b5437a4e0180da025a6fdc30b06d60d525d9cb3b0a562eca6fbca470c1e33026fac29b050137ce1ec8c609be301c42f54ded8f822b826f5ccc1147a2bc43274d1786de33a20a1c1431a2d37a63d287990a6d35a62d887c90b5a14c42204cd387b235a23b4caeb0ed10b2e6698db28087010c16546a19bc61a8217cc2f90bb115162a28efb1dbe3b9a6d9c3cd10be36cc1154de1894a324a6efc459120d189e06586269bbb08ac00285d89baf0c2c1574dd590be28f26e7c52b15de2adc2e18ae110be330451e86151b97204c31240478bb611140234dc98a421f1a6e3c52709e537063f48eeb0dbe3bfc6198dbf9eae2d0c7a285b313e51f3e1508c608cfb1f3c4e2402d805a19f26bcc9b319351ade0668d78869b0d3401586b69aab36bc0158d54989f0c2c6274db589a61a526d9c813100211aa58acb3b15de14ac3e5861d162934c67568d309b6315245fb4dad93321d426d5c7bf136136867408da098c7318c11346c58d8a0b126d4ca45102228f25b4c2d316d121a643486489b4f036c06580d116ad328e6518b3a9b4b0ddc7af4da3858e13042ce46c58b8e1ada300c6c50c0132967508ea3194a334a5d7c817166d2dbe2678b6e81eb03d42ce47a78a2a173c3d3804896eb34c45d78b749b433a5428d4391967609641c84d9f9bfa0cca3c7c6c30f3a1e3a6c9cd931a590a2617782888a373aac69845018a3614026cec2a710bd0be617c8c7e824f098404f8d2f1b7a1b7460681269b37068c0d282249b3337e416fcaf505be1f925c3c6d9024d075e0eb8b8703b1365e0168db898631f0c61845c7805a1a1a2b6ca7b0ad9147e28f85c69a0b34140f94d919d5634c47694d4195823502685c85f14712fd66dc8dc317ea37346854d8f9dce2d7a6c6cdf905bd361e0168db91b992da65b48b3e86c72cfc1b18b1f05992da61678b69059927ce403879f13e61f5a556c7bf155936164018ac10291180630d860080a3014404c882e94bb09e40848a5c9b07307c1e84c6b8a4211021c1c24f0706327a569c4c918d52b365698acd16a536061138c418a4e31025fbc7c30dd62fdc1724d7d889e10fc3ea47f58fea2e526bdc5e3045535e606083cd0a4215626bac93b157d35ce59f836f058d35c64008a069adf0d5c2a88c5e8ed31f143b44d6d8c3e07e26b5c4b90b9a1d526b4c52d18c11ca6155822b099a1ca26b3c9c31a9522a640888a9111d358e40984849ac32cf46688cb68c071a8c30186689abf18943aa4b3192762cc26aec6d91aa1356e56e8b529ab31a9c25c86629aaf18b43ea4d439aee350a07ac0f50b41355634386b69aa7)))) (q (q (q (ReplayFast.packedGroup 6 0x41418227116a176458d80e5098e170408386630f622cac58c80c300f22124114487d968616cc7a2828b18363ddc3c38ca1057a182473c81c91b312126424846104b222f20cdc19b010a0ec449f887d167e261c45f8c390336230435b89b7168621f459f8a630fb20a2c65c897b14a6217c5d08649120e18141ec8a869973230443e8b3f136e261c2b18837130130e639d8b3a950b217c65c8488917f2d0c59f8a63051632f41e880550f1a1304255487d83360ec4042893f0fb20a2c1b784250bd20f440d2806d0f220d7c29689c30ee22bbc40d8c608ee30dbc1af81a500da1e4429688c10ab224d449b89390d6e308c4e1822f1686158c59d887d0f6e1f2444285ff0c0a08ac45f88f713022e543b88a8490fb2d0c570885f1742241c1ec887c950b2c6c11348f7968617fc67d48bf9686262447b8c38910b2d0c45f8a61168622fc56785dc90fb206c630419b936e21f42958009051610245a1819b0ac626dc43e852b001210241b784ed197a099c72a83d90bf22214630419b967e261c53184ed197a099c1ec887118c105be0b7819b0e5521f659d8009032e0c6c4db88c10ac60a2c2048b4310fa25ec4b284ed0f0e32f431e83f104ce349c1ec86b70bbe164c64c85ff0c0a314458d885b10362a1243ec7c310f93316293892690fb102414580091676158c48281558ac6206c5a1885b11821adc0cb89b709da1e1c65e863d07e2099c693815507b211644938527044e33ec58e8b1b10be21f261cc5371741304e56a8ba097df07246b2877897572cfc60988cf047e15bc1744ba58892089a553c85f1741282e5208a431b390486035812103a927760a28cc686370c8c18d843290fb2d0c47b83cd0feb18143b0478b8f3633443c543ad8332065c1d6890487d736dc5f78d8c864f0fbc193438387d60e0a3bcc4e70d56364a3aec5ff0bb917e63e082688a67299c3c344f98db620ac27c44658c1e17e21eac63d09d904a62048b3902e213b2004c00902520a2c5a18bab030f155c3d0887d1ad6217a094c0090f420a2c094842b168615245d58a471ad6217c2d1837f06ba270c4628aa6825300243d0840909da18f465e85490f0e0fc40a2828b1ad62d0c560818702510c7e1c78d14830f2d0c06680db0c0a30243b0417182a20892094c28b118a0f344f6831f06ba2b944e18a8680130a2c4628187167e0dbc2128129161a2d0c56081710fb2021421583b1085a17a45d0893f1caa019c523835f1482290c29689c30ac615642138935079a282c6498ae100121d743db83d508ca14da0b8c187167e10243c3812913660dbc2768cbd161a158c29983f10c7a05445a18ac1118a0a2c5d589d715ca291c2ee8c3902e20d7c49f80011bc2206c7138b1b08f91196530877682e32cec0cb8b3f07d60f9c1c6838918fe097c21f84190c1605c41c84129830e2cfc212836f118a0a2c2048d1716862b04094808508560ec4232412989da1e1c0a88cbd0c7a0f9c1f583f107a61bd42b289c3071a0e244268ae502522a745ff8b0916062e842ee86090fea11c40cb8c7f04be290421f853116a233143bc412995ca2d0c56088c5051614cc5d589d7148e17745d2847102511fd659d852b0f822f4a3bcc24903b9119649f8354884b015442e41299676065c5608d1706de231437a83551386159449f800105062b945bd8de1150e131c00184af0bb216ac20c805d0a5a2b842e282db0eba041c094866319da08a20c3c187118a2d0c53184250fb20fd42ff8ac1161a2dec37389b30ade158c62544259686061c462828b08121e1c15e8a631582261c5868b7b0dce1b942b7877d0fea12dc6f041878812061c2158cbd09d9061e462828b0dea270c1c784650dea270c462828b032e109454e8a9516122c0c5468a81030e02141d8841d127e2d0c5d083551cae217c5218a63057226842838709097a0a9c1fa80790f0214c4238825f170a04547114187884a2a345818b09152a2a7437a84090f0e2d0c4d483f50bfe23144e18a81051613b431e8e5708ea061c3bc446596762ba436d852b0f8205a4540846517a608ac2b284bd13ba0d5415c89a10f02298c5a14e238f6e080c0034187985e156c4268530830b09e40c281870451109637a8425168623144e18ae515020a2c56089d71926298c37386e50ef211d24e8c93f07a51de62048787057a2c444e8447598a2217c23a4425832e1bd41c789c3118a0a2c3ec8085076210742128b43127e241c5d58ae516f6298c1aa8ba515020fd459482b91342141c23884bd00f224d43c08b8503aa03cc08a8777049620143bc8b4a9bc7388c7ab49e393c62d3a6d1c78b17be1d92479cde30665132659d8aef099123b659f88f311da0d9c6d14e31818e181c7184e7b897617342cf4e758ba60362736c3311cd921864308b3a9ce7217c3e64cd79822335a738ceaf098539be3808e789cdb139c6c94e6b95b2145a734c3f107de30d661a877c9ccf200c43348a592ee25d413141b99676187439e86ff03721cc2438cb3f106e21c43d641b9827206e239bc8a50e6d28ee1b78b7e934f269c5de46b5879a1ad429849a78ffa27b20dcca3b0372269c1154c0789b22fe2495c92d180e24aa732ce7705bd398e3168ac71a491abe59d87bf0d861aba4a2c91310bd1c2656a89450a0e1c2464c4a4f9142293c07587a89cc3065c5f649cf9382) (ReplayFast.packedGroup 6 0x14ac1e6881315de24ca004c0c3010a262c5a185490f4235ac004828b081223044db816f1676065c0c381a70fb22e845648acf120e0f6454386050f0a298c5338b6514b62cfc0ab863d0bd207ec3db87c91ad222142988755182a08dc2ac84c100f60bdc29682c9069616da0fdc9b71182262c2a487a105ca2c2c56c8c1511fe11620d3cb43051614cc133831b1a4e0f643fa8c8082df26dc460898b168615243d08d6b051614ac5c381870882186c57783cd0892181411384b3093623fc64c8ba10fb214ca042c73b1b8a030c6708331072e027c0058b3b00561c440d38b4302de0e942d983b1010a0c7c67a8f570fb23c1c7a285490f4235ac59780091f460a2c2048edf0e2607ec5318b65167e39e40a28f770e3237bc6b284a90ef20ce46de86dd05be2fd46cf8ec91b1a2bd46278e411d021f844e1869309861f5c28d881b067a318467885210d0e217c6098dae83f72d0c2a487a11ad60a2c4e081fb0f6e1f241468b430b4624ec29089a31332110429b88eb17410a3642f8ba10f0a241c30283d9045636cc5438afd11e223ac32841fb968615243d08d6b12fa217c5d08785120e17fc30283d9150e0ee447888eb0966126a0d3c16f0fb22d0c06185490f4235ac1458199034a065c2f48b3b045a1f0430d81fb16761f042a4852b15de35441dc8169116a0f345ca81a7090905be7838b43018615243d08d6b165e33840048fa305161024299826702de3d5c147800904ce10245a18533018615243d08d6b05161f045798201063610cc6938443051a2dfc1ae89c3156e217c295876118b631843028dca851f2cec01581971a4a0c6c6938edf08863b2438983d9051a2dfc1ae8cf513860a5c60d8a47148a177454386250bfe0a3c1dc42979b8a0cc41cb809f00161c4459d8b430b6610242998f4505161d845d086091b5e3ddc2768dbb1bde05146e88d651bce1de419c8d9f06b621f4732428f89661d52146cb430a6635ac145837f10fe217c3b08605045613b43c38005028a0ad41468297070e0fdc1c2420183f618f4276416f8012099c2048b430a66030c2a487a11ad60a2c31c845708ba2cec3e0852b03f60c6c2198d27088605bc1e6820113da230c14789c306ba0ad43c3428f8a5631843e085490f420cd460684b30eaa203c3124201968614cc1458b3f13ea267c25f85110f0208ac0028afd051a270c14b835d070e0fdc3c38581070905be0b78b4283f7066419a416f8c0a05bc3b040c38e76030a0cdc887045504962958ae115de2d0c540848910be18143b0862d1a4e34940cc8bd281ab03a43be40cf8a562b845778b4315022a12061cf451686066c3898edf1e0e00247d18b3b1b8a00ac0cb8def018639dc45f87d9010a0e941d88f57127e16cc6fd8ec9051e0a6409280d5083632f41e8805510663594130809f00161c4425481fb15aa36bc0678dbb19d2374467a8de70486367c3bc8af5039236347bb87e483f73b241b28b430b662cfc5318e771bde3d143898f070516102463b85dd019e097c6748357040233d41c6824302c9035606188bf010a066c1d8893f1bf63b241b28b43074a16cc7ab87d91cee2cec6f781971b8a3d143898edf1e0e00247d1828b08121bd418f835513860e3467a8375048622ec5ef87b70f9203542f3862d15aa241c227816481ab33d41218ec916860e942d98f570fb22cfc5318e771bde065c7a287131dbe3e8c204870901aa0dd45a18b3f14c62f8c2838671079a24740fd48bb833622fc1d88085063e33d4121893f06aa0dd437a838d1386030c6fd8ec906ca2d0c1d285b31eae1f6473b8b3b1bde065c6e28f450e263b7c78380091f460a2c20488bb024218b456a8907089e059245dc19b117e0ec4042831f19ea090c49f835506ea1bd41c680c31bf63b241b28b43074a16cc7ab87d9167e298c73b8b3b1bde065c6e28f450e263b7c78380091f46102438480d516862cfc531828b038e2f8c0a4822b097a12aa2f3cc1116862cfc53185dd174218dc2ff807b077208b425b82250efa1e043c880e90a5a1714590813d10bd07ee25e8b210f0104864618b43167e298c2ee8ba10bfe0ee463284b70efa1e0407488ba81ab18b4483844f02c9033e02a88330f1a033c06a812082cb00ac1cb809f1b5e36ec6e88de71b3e2bd4005871109523ddc3f28d8d03921de46b2814507be179c0b281fb0b5522fe45f8317062a04a2338cb3f1686395c5d08a430ce2298c5f18a87097a12aa013c073004d22fe5a185b300122cec0cb819b06363b240618b3f14c639dc6f7802b1b8a3d143898edf1e0e3e8c20486f5080a349c1c78f5718ee33d46d782430dc20e5c388809f095236ec6e88de71b3e2bd4424cf7709da1f940a28bef1b19030e0cd8425098e1f0c06144c7810a0ec44e840c381860c5c18a8128818710240cd8b430a66345c67a8243072e027c1938d650ef236f436e8dc5167600ac00587111bde367c1ad8009032e0c6c7648cdf084a0dbc1c187131dbe3c1c7d1828b04ce1bd420283551a4e0f6422a89c307123d5c2b280a310fa2e8426385dd1822230c46384710bfe089c45a8623050622fc3048471167603a407285bd0bc61704296885f020e000c33185d90f622cac58c807b018608a44248636917f2c6c42f84d50bc5131e540856516762d0c14584750bba000c57084710c1217fc29685270c46)) (q (ReplayFast.packedGroup 6 0x15246b58b2f0e263b7c5a185b31e8a3d5c1d88fa31e0e10240188319061632f41e88ec916ca08b41b28b3b1b8a00ac3888f7713ba35943bc8dbd0dba11243aa84c1097e32bc73c8cf5110900c60e287d9074a034c06a8ce106620e5c04f800b0f4215246b58b2f0e263b7c5a185b31e8a3d5c1d883af1f463c1c0048409063e33d412a872d1b7a1b8c071820d0e76371436e8f7713ba359419c8bf506660d6c018825907e2298c73c8def05be3b241b38c4f05b20b3a071c0d50f4215246b58b4316761f04577861b0a56038c2778b8710be27740e486050c2a05a451b872b0ef620640c78227096619a2224cb430b960b0c60289c1030d0d965a18aef08ba1fe440c816f151100c649d85210062274212ccb4310be0b0c32489070c0a0f640e4420d99c20cc41cb809f00162cbc12a872d1b7a1b8c2a487a10e262d0c2d98f451eae002420480e30c36371436e8f7713ba359419c8bf506660d6c0f683f114c639e44768ec910f907b65a180e30bfe1e842a48d6b0eba192447585a310bd07261e68d630455038e3d085491ad62d0c1dc84b30eaa172c42f80e3174223bc474849a81c723c4475849a81ab1e842a48d6b16862cfc5318803133e12fc4fa816f0b461cfc3c08c3908fe0b0c2e785d10a3222dc56481ed11e22d4c106848481a707141d883af127e04840e283af076224fc6fd8ec90e263b7c5a183a50b663d147ab8fa3167e39dc5318f7701aa32f4214841b07a201543c688330982359439d8b3b1b8a00ac6f787a101a6121a06ac1c51eee1f645a18b3f14c60e94401816f1cee0ebc1d8893f1bf63b241b287131dbe16cc7a28f571f463c1c2048c4b13de1bd41aa839713860e341ba809f001608040158def01aa1c2439d8daf1b8a36ec38880e31ba212a428380791bce0f346cf84bd04b62bd43c087e501e636342df81c90a5a1de42db8d65142217a20b2cad51825048621283d281a7098404f800b0e2212a478384710c1236bc6dd8dd11bce367c57a87e51b1a07243bc824319ea034c67440d5832e2d0c59f88031cee3b242d98f4501aa3714071812117be179a071c1970e263b7c3168ad5120e113c0b240d591862cfc4018a630f82186c29583b918ca038c06a85f884031cec59d41c58892071412c840909da32f42048b430a660c9c3d085491ad60f54133820107b218b42228c5309de316411544fd967630345d944ef80622a044e1835c88c315243d084f7187111262248315062e04a2224c1c50012043a0b6c52b1675043e13383d906de0d5405186f5071a0e241c1842508121e1c276812907ce0544140829b0f9e14b42958b3b032e337c63f860b04de07e4230824902da09e40878789045107162048b3f11fe09641ea8b43100607142048449197a13b20e2c7a10a92267c25f873f0f0213b40a28cbd09ee0804312862d088a0712224cb3f1686200c7a287131dbe102447f8e7704b23e8c7838c4b13de1bd4133839713860f6404f800b09de2cfc5a188030f8214ac30d8449024913be59d8dc50056349422b8711088a37bc7ab8ec90952294c2d98daf1b7637446f38d9f15ea21220c0c1811c7205c2161cb4310be1e0c69f84ee84b3231c60887131dbe10245a185331e8a0c646258397013e002c1ea8fa31e0e099c1ec8c5b064e35943bc8dbd0dc61cec59d8dc50dba349422b862d088a3d5c76485b305860c6439d8b3b1a4a110c1338455032e337c62d83d9001210241b784250dea0d541c480a30f0e13b409483e70c1605441408c7f04de09243e7829b0a5a297412c42c38f4215241fb875d10ca306c7bb8787096637bc27b8b670cc2367c61c81c913d60d6c409846b1b1a311c3f28e790586267c422835d1156270c27e8c6098e72c94113475d968634fc3ae8605148e1e0a3aec549168630e411584b30b460ee4474875c94bb11840b68a5c963f2c7c30582ce8f9f1bd41e989c30f9e24fa62dc40916862cfc4018533133e12fc2554c4b84860cc467a89ef19c130e63d08d5e98272d0c5318c7683d717042f18a0a804f1764013822883b707940f581da8b7f17145ef85be97f7267c25f84aa95672d0c53185ff13c20fd2390cb470db61c82088c5d9022231fa004cab3001216d45a14ab380122d1c5ff8aab16850f2613683c883a3121451b8a3303a214c212cc25915652fbe2b189b717dd0d2e49a83cd097a0d2a5f7c56f189516d65a388c50b690ba659f883d05d12c865a88c7f04920762224c44918c92bce3d0854909412b5e46089ca956f31cc6504a85927e0dbc1af4a53968614cc56a860918e928b63678c9293a30d744e18440832303e43338c510322063c35d853104762d4a47fc3f10f0d22fe1dc8d8091771b0c3e0833482e3055c0b84213945a2cfa107c213041e08a2443c5e907c9221619c82c110fb37bc16f47d78bfe1982396c779161e364a338cf77072919461ec890688bb186c2a7822687ef12e43aa810716950e1e469857f0a2230521c2c36f1c7d0d2e2be8662856b1cac3968bfb16750a5e0d28066851f114c226860a840334942198b3b0f820802146cad515ad07ee0ab815107a1069e27b80c389662192004c009063201f45a180c30a921e846b5828b08120c5c65e8b6502521f642f489c1030f05bc1e6822d16861104617852110be36cc32485ff044e21bc5ca416f968618145238784810b) (ReplayFast.packedGroup 6 0xc543e783d904cd0b8601882e104762acc5f742e184de0ccc5a1826f081200c41ea82df05c2200c5298a630706002418a82a10dea270c1c4838d0d922cec3c3810f07ce275c2138c7f0bba14b4176825e86670b64009812885db106402e42e19686349c65e83da85bf068c3ed812085b324fc09042c595c21222158c3b1025109be5a18b3f14c6200c4cf84bf0955096e57d8224847723044c38b4314c6200c01880090812158c4db898109da0eb465e8d2712f21f4c410859307b2326405e85ff0add083649f8354840338cc45a80f9163613aa098c131127617920e8c8b50fad069e3cd86090ccd06865a18605148e19220c8c19716861f6412c82c310be106c6028ad50c9205bc0c0cddd04bd0446289870a819f1f0406740fd9756256a06ac8c1159224e466640d393b238ca05ec22f0a4e2944094403180622d1c5ff8aab1685019e27b8661079a27ac4f640578d4e1992018c40900622c145858be112f625944ba80670fb20ec45a18057197a0d441e88b65045a01543c68e33098230d421287a1070e13ec275864880af019c5a183a507620ebc3ec80311eee2c347d1897512ca25bc4bd8be116162c14204805700ce2d0c1d883af001202f41f88a63167e16a416c8a84817b019c1d883af127e2d0c3ec803112ea25944b7897b017a0e3c1c2881b16022cfc049880302de0f344ad857b1262194459d40bd806225ec4ba80670fb22d0c71989650d6e1cec59d8259012602f42128e45116902f6033803112f625945a18093084a17a4117840913ba0ec41d7893f0fb225bc5f08b1b052e1dc429687f915c2089c3af80bc80af07144ee819107e22f945b28a6314b637bc0b8863d168607140048e3301a6015c1c7875310361b2459d826d010617ac07e807b0301034e3898edf19c20cc41cb809f001635943bc8dbd0dc639e425487a116860fdc38c83871e8a33d42d18b2f067236e46e9870d1b3e2bd43f080d508ba12cc06940d5967637145fa8d8d1d021a4c26187e901aa0d9c7648d2f1dd63bfc19f8dbf06f63bec7738ed30a360cf40888d55058906463ec87a11ad6168c39d8259167506062e98c1482231e9c56a85150a62317a06ac7a118560b3c2978b4b05ee173c56c8db30a622b2456e818f0475034e3e0852b0b86156449c89350342323c33440bd8bfe03e2049c99b167d019e0188b0d160a2c2c5f0897b12de25944ba840901a6024c1ea87a109da051405e8b4300ce03540948cbd02a22ce43c3818100ae0e3c71f82b105da20746cd811108650606117840907aa2f843d08b4300ce13b40a280d30402168c2178259034e2a1a06ac40907aa13b40a287a1168632f400480010542035459d8d25022318b4133844507b2314c5de89311aba064205ecb3f13ea12fc5d6851109ee198c38e8c6e812700c4586897b12de25944ba840901a613b404980bd025232f472a836f013a2d0c59f880310e2099c6698296817b32f472a836f168600241508b3f1006265c59f880305d2099c1ec8c61150e149c05e40bf92720d2a05ec86502dd024e5a18031081213b465e8151028a1e1c06983d512ea25944b7897b17c22c2c5828b0d00120804692862d0d6e08340c0834f127e000415081d1197a00240a8893f05020a6c15083e706de3494049862d0f621e5c1338197087e0f6422a848505be24d449e80ab05e20e8c29b80bd017e04445958363100632820e8c1d1163603e42ff822704ce149c6f941d185c20f641334181881200c44bd896512ea0f5406984ed028a2c3465e896f0402349400487870d6e08341b78be106be0e241c681810f4207441f38d2501260b7a0e8c129045e10bc4328b1b150e12cc27b4181806210242768cbd12f625944ba83d501a60514586896f0402349400487870d6e08341b7835f071a0e241f380930c5a2f845858b050e760b0c58d825b08121e1c6928093001213b40c087970ebe2b841338197087e31fc29683d904de0a5c0fc81290c3e0a840e8425b81f217fc1338197087e31fc1ec8b5104922cac036807902521fe4150825a85c312145438191926a181433386b903210b7e6928267032e10fc63f83d916a209bc12482a105020a6c630852d0a5629740fc425b9a92089a106c62d167e200c4cb844510be1fd44ad4201828a2f845858b05161a2cec3e0852b0b862b8413383d9125a2f4c24489390ec6181433386bb0341071659f899f12d62cfa071caef166103563d08aef08ba2cc425984f71b6621d464440d387e21e1a033c40907ee0514276403180622a3454f8a95153a2ffc5848b030812019c3d085491b8e35ac071842b1686035406984ef14b62f945b288d303921f3431e87f915e621346b487550966089c3078c7a81c7019c0188a8d153e2a5454e84090f0e13b41f88cbd01a71e842a48d6b058613bc06a406780622a3454f8a95153a2c245818067075e0ec4215841d085a2d0c49f86f502420d544e18b3f06ea141c5408a631826200c1fa8201127224d412c8ba11cae096c12f857d0a6e323c71140678a9200c420483d501c600c42a48a8d153e2a5454e80090ebe2d0c20484ed197a1bd44e18a8100ce0b841404067881213b465e86f5138627bc0a8878707e22ce4094893f1b36019c090852d167e2b8406940e38f861282069c80308e900c60e287d9074a034c06a8ce106620e5c04f800b0f42))) (q (q (ReplayFast.packedGroup 6 0x29dc207453d968e14f43e944c5968e1dac60b84c48e5f1cbc59d45678ace2d1a04bc313012d14ee59d853b0e61035606a8b408f4f300459e47a391a2278a0cac1951c01153e463854e8f17231c620425784ae3bca3c4c85f0456204c5d84503850e2da442342a18a060a8232dcb4509da2e443c343d9833218b4548843283ef2d0c4eb8ac310e507be1ec865a808b223c0f781f7008a29323bccdb1167d1dc63d085d08edf2a841dd464f8c9e2d023b1c9d7187d11ce59e8639167a1e844bd84728ebf1e8407a475d83320f6454c87d28e8705c42c1473f8f162cf2396caef15251cae11a87588e43181413b471595922b3c5a9406b80d62d02120c803048101260248b468e1b20dc5ac8b3e8e132cf437bc8b50f150ca65a38d9b12f101ae2228197168201dc194832d00d60224013460d8c1a17ec51546f38dee1bcc10a46bb81a2199a1a0c28b0651095e77a834104ad1a4e29689288ccf189411585210b8918a6269855f0c51195e3678ac30ed5194626082c881c3038406c464f850e0ca2305c3ef03190e4659d8197072117ae577852318c1179e3d086391691174631c8c588b9f2d1c58688d70e42307459a45b78d9e2b0c3b745b5986e089204bc06f012d16c63048ac30f0501d603a81d68b5b299c5a1459b968a0fc41ee458d8c5a2b0c692457d967a152465b452f8c7a0f7228cc94312962d4a277c7ab0c0513ae1ec8ae90fa512ae3fb8b94890729d466e40e98c7e03a223fcb3b00c6007401340639676176411485ab00c62dca14eca7516ed0a0e141829c88f301ec03b847888eb26cc241430398922a8217dccef0449010e2d48042856f262c15b42f983fa07fc17c82fb060608a201ecb3f07de006400d803c88c3092c62a445d9586235c5bd4449967a23e434244478f6a1f1429844278a6233da20ec24b0bb2009c08f85aa87eb2c34692432b96822efc19543e99b6e1b746e9871487ab187c30e81ee875b29d471643a78a2a262c2d043a390be206c51e4359938626dc1ac4387934231721c2c8f91b550dee25f8a630cd50dd61b58e5486cb1b3422343638c8e13b21a7c99f12250d2e4d0836b12b50cce5a2814507fa0c9e1f483de85db0ff41ef42e19622209216fcb45074e160216cc9c10a4224ca168ccaf04490b164cf84fa85631d0c3a242a18a3a111a14dcb41119e222a137c81710c50966006839b00e21e4211dcb470db62a5a100cb4715ca29fa0fdc81b1a4507b640d89c1111906464e1838f12f9061e2b284a082cb12f45a5415582d228020a8c165168504a659f8a63186904964cf84bf0b35048641b8dfc81d327942fb409981321e32064c3d1063d02f607c82c2806326dc16240099686002401885b480cf2d0c40081c680931294262403b8a8e1fa2004cb4304de00ec2a4873b167600ac6708331072e027c0058dc50e22065c76f87a1006200242048d6b1382206c03387d9074a0ebc1d88f5701920fc45308a5b16ca2f9431e81fb05ca0b6c3db87c90a6201244608f07063e33d409240499ad2116422089310eaa0124483852d0a42193c72086570b1a314c638805d017a08aa064c1ed0251019e137803b13821e842a48d6b006210241938067168614cc1ea87a102420b92033c067127631aa05ec2030c69019e39d8b3b032e1e841378b43001210241ea8533064e03a4594897901922ce41e88d2704ce019c1ec84b3017a2192094c1a1079a2cec5a184410a4208ac12c8801030e0f42092cce106620e5c04f8b2f04aa1cb46de86dd168616cc38987a11e8a002420481ed118a0fc45318fa311da39e47bb89dd1d920b046b2833910f903a60d083cd150e11041ec8ae50a4203a2090c7a116860c640f68c11118a231c60d886504ce12cc1ec875508c216b42d8880110262bf423540e98faa18b416140cf968617fc4ed85dc8193004c00b82b0818b0dbc1e88e54807709bc5a1840906de109406287d9075e0ec42f483d105b224fc1178e551182158c4db803b0c7a22d45b287f9019e1dc201dc0c504de0ebc1d882d9118210941e885e9127e0a5c2968559126a2a141c683890d6e26dc2b1836f1caa01b46cd87d9001208ec01d8d1107062d0c39d8b3b00d203a41f883e7032231fc57087b70f9203243048b2b04be092421f8b1e81d30dbc72a85a9073208d41e687c315c103261f88c9d01f21e8c29b40c584de10945a180310012031411780af0172149c6f080c9136e03a400b8128821f2bac4e240e987a2089413382a11be5032601880c5017202bc5a1800904de3784293822f084a0ccc09440c588120f545a185330062031446085630d6e03245948e2713ae38cc58d8de0819300c40628563075a23044db840907aa2d0c299800904763444137836f09da32f472a8d2704ce032459d87a11b4603a44328155163a23d422c40e988122d0c29988c10d6e158c1ea82c301f223dc10040c9936e158c4608b430f8214ac06785f9024a156443280e911ea2602062c40907aa08ec1378b430062002416f82e109da054465e8d27021e275c5168ae5173a2cec1b7803b084a0f4416c81210dea1f3c14082d10a5a0a6c16680c50bb2032417681d885c309bc0048319118a043a11dc26f084a2d0c401823b0fb20ebc1d885e9127e0f4416c873b0ee108ee5a1826f084a00c400482e1045e02bc05c85271bc208ec0948333802e) (ReplayFast.packedGroup 6 0x2b043f248b19162123c0c6479387621e4a488cb3d0aae2442491cb4314c60682490c923124131c604b85e898df02d40578a63096e233a3a3caf115ca14f2101c74704062cea635c7a11679317e7bb8b45168e065c7d184051b7d31765a3819715660e945a245bb877216ea62dc3a51565043e53887c91616043a4e2c7c316162bac4e2432787f60c9a4e2ca731389315608f85aa989b0df43274c4b8f422cf2620c0770203040401c80d88b9313642e44959968235045608958987f0dbc674483d907a32aa61cc6e7105903fe07f8c8a92b325642ef4087967e00fc1f7836f010d112659e84a5089130de47183de986b35dc3558bd28cc70fa46cf43038606198a60ec28b1ae518be2d6862e85b324ec16c4c179182236c5a084450869304e3ec8d2098230dfc1aa42eb89b60bac23d47a58c3e2bc45bb46879a861a1a3ccc7990f4a2d4a603cce7168930165a1899f100621fc73d89af0455135e67d8a75103626cc26b88fe8e5720643e842578e56095a600c4b316952ffe40d8a7519352ad640d8ab48fc30dac10647df8fbe1f846818e988907206c2414bfb9376205c67d888c90d729d4626445f8662117a3a2c52b0b9327042e4446f8f3a145456a886a8563227c44e82b108de1d125facaf104cd2f9e0a18d0e8f1f155c3c74be596861ffc5228a8c97c7065c59d4bdf994636325eece19167d2f6e4608bdc97a735fc6c94a8d951a2d0a306c0b3016e02ec372860c977f1f641d28bb097072e0c59e49e394ee278a100c9d704012ee60378790975b01746824bab98ea2d0a4c6cb4313b226325cecb3d0f8612025cbcb411182164a5cac9b3102a249a405c80b0fe61f425c3cdd11bcd2dee31286f28f97273449642698f9609a2505cb3f1cee2bd45054b69850e24525a4cb05110917562ea8b4494ff18945334a0b9e8a3a343808e990fc629fa024c841009117562048844876f1f6453b83b71479087610e85d514152ce642f8a0b1c0923ae26788ea966b0f34635822a966326dc3e18e5f180e1364420883f0a4e39743a78226965b20f42b041b7902606dc0d982a294cf1e7453345db967e176c1f7803d051208a226bc4d70ca12ca63c9811d03b52c7e53b8409146a204c47c8b2c963b03cc44b40318f8214ac0184afd936e1cb2579cb3b0f8214ac0b44ae18c2636d255bc8d919892a8e3e08aa295672d1c22b853c9563385c5a3413f825e04fa142c2851be9183e3078e2e84ef0fc413b48ef844e15bc477437b8c0a0dea54fcad913392a5e03d821494a314445284a939a4208aa27ecaef09f9193e5a08077088a193a548cb470dca0802490c92117612a363bf8be70f0919ae304866a95131f0c3134a7f9d5e370224dc4bf093522e626c88b894cf143c10a4a5d95e22b943ea4a558a122d32529c4bf0cc129462e5893b1b91293e5788ae90fa928fe3e184e10d3928de53b865a945b206c5758a711479057e0af8cc091471e6c4d242fd91460bf459f49ab82ce26aa500c7c30ac6301a4f5c0af0166083e67d89b31119063e0be818f0e15082e1138b1109690826107820b041e08241fe420b87fa082c11449e38c7a13b24eec5e30b82044c11549d18c12233a342cb3d0c721a124e4cbf10cbd269e67a805119c1268659e8b0d033218e43424475907e11d2398c9c10bf11bfe0a68ab082731cc409c86fe9337158c4dd85e293032fec59f495985163442092c9590f5614545ed812492d712dc09449438b5a2ada49ec4bf1349222e057856f111524ce26686a7077524c626d8053172516ae0cb85aa8b8714ac4db87c10ac6170a497c35713861b2247fc227102a1f4247bc1990d9e0fca47acb450762215a478c9c90825165e1f8859691df2f4442648ed9676128c2918aef0c3a29f439e822b10be204c51f4415882a08020dccb3b15de06e23d4cc030f510ff61fe840716a123ae450842091d30ec41e848d3967e261c61a44cb86161632257c4af09960912468cb1114a918ee26b88410aaa18ec25982448ca32cfc4468899048a0bdc32848ab85b214840a785c4911719044554867968e388421a47fd933e12fc5318e66858b12fc41b85570f420b1445a899f189213dc331841311161ff443348cf916a198245bc7bf0901222e3aa8c4918dd22164cf8acf14be1e943bb487d80122d1243accbd0b051e8e18583748e9f136453a84508e3f13042d245a798be0a2c163442d8a9214444cf85cb097e1e842d3434b885a23141d883af127e2d0c56083a508561c7c462883706951c7e63c820d06a61c7c4e187a30e9e2b9440d8117044e186414e442d885610b41d883af127e08b42f488750f2214b44e0874e90eb08b403685e88ad7104c210434b87620ebc49f842b0fb22d0c4018ac114c62f8c1a58355167a21d42b58355161a09bc6f0487586aa0d7c5868e5090e7089c269890e84d709ac6c4809f04c235945cb8d8a86970dbc1a54427884e2d0207ec0fd168106760ce8d68824f02bc09348719682267c4d342d182e20b421c2c385167921ae06d8e308c9b21ac3264863949e2cfa2d8c5b116850ac610d82b081d31b940744259834a0962137c9d904dd21364ec84aa8243230409044b58c8a12d2424ce1f167921164ee8b4489cb13945a347f597722d1a3f2ce5716851f6e6ba8b408ed329cc3b447d781a235723e7c92f168d1dae6668b40881f)) (q (ReplayFast.packedGroup 6 0x35be5a284090cb533b67408cec99cb33946b74d9d968e366c3fa4d9999762c8a556c639155936562b283549b1b2cf436788489b17003c1d581188e5b2704396402f967e2edc0174d8993220c926c0ce83067935d60b7848a9ae70dbc1064d71967a1b3c6214d698826399a64ac0c1192a0f3a680c9b70ac631b63e08c6c904f1fdc41349ab89b226ac5b64bfd9a022cf21f2c3ef07c918ce3198bfc9abb39c46ae84c2873b028c1ce4d638d5638742e3407583fe01d26afce1b19ee35766818e949aab1f0c31c87289aa32d0c3048ad114c22eaa6a4c609168534b65318a528e37190c38d4553968208fc2f243318662364c696855308bd0d5e4e183569a2b14ac68a4d438c5a2b0c21a4d41936604ea698caf108ae28f265ac549196934be115885f1ae134a667a8b2f08cd348e6c98b0f04850bfe29082fe92d725ac59f4d018f421202630cd0116791ad649c86ad0d69289e3228db4944702bc67d8d2893a3298c4e84a1f968a275c5a38a27143e27643ec8b3d18c22cec22b8a2310ca22d46da887504cd288e2938a2298c314ac511468996b61e8434447258e4a2a825d9ccd30db9289659e864517ed10ee22b81970875288e59e8bb31682289451189c118c134564e08c609767275c5138a230fb21fd43e7819917651d8669387609a1f1eac49e4d0d88be171a680c8b51221274625b89d08e6f1cdc4ea47ad85621eb2667c8d9156931364d98c4c8c6b080c31a4bfb9b86171a3a0cb4507de396a35cca470d721d02479ca751036226245ccb3b1b8a00ac6e688f285c30b8411348738ac622e20c1c1830f362fec5f081ed1cf220f45e186cd0d9633445a1856f097e18e43fb856110e6219439542438486364c69685531c39060e66781831aee17540c185531bde333c68b8cf5199a359431c82431b261c4436188488307333c68b8cf5199a35fc6868d011b2634b40c18d149a03333c68b8def19ea33346868d0109ce1b8c13e8d9f178a343c6b28e1d0d56365a68acd651c39343e2ea8cce9a1b37bc6678d1719ea333468287110d8618e44244d05999a30d2680cccf1a2e33d46668cd31a0235dc6258b4303da39e466785d5127934066bf8d931a5a38746b2818318692d865b08b4099af35943558e6c96c3200c56a8cd716c1198e37086628e23139c66986e30dba1c4258fc401163d0956666825499ef3ac46974c479d623652261ceb109851f7e62387de99df311c74d4af595ea1f7a676caf51d35339e6f28d8c84d709ac6dd4cdd84d636f2005c26b0015027e04f8dba99a7027c6de44e7813e002a19cc3391b710cc619884e6872f0cc41cb42438486139a664c3f114ee1e1a503ca63140d202e40582269287250c5a145038a062cfa5f7cb0d17dd049e05c8126986f30dc5a24bdd99f62f7210fc6cb043d112e4e1844a982f305c5a34415882a2d1a640c6d90dae38da47fccfb11fd234605d88d093cb343459e46eb8dd62cf2159c9e505652f0e6408b3c864f0c9c5a24793828e1e4a3b1c763168d2e5646a8b948f1f1e3c59e420184022d1a32bc657168d0a261448b3e81af2b4406b488b8166222a2dbc5b7168d27864638bc2905b02b466442eb94ee0baa306c9e10c19149629286d91059183e4ed860e827f064c09f4ab7936e2ada41cc0b1004509be41a826e81a7230c06944b5907212d2667c1ed139e39e24d5c5e31355281e304885f10062b54503466b8c722a84335484d907623544264325906e0c9263fc31917a228ea5fdc6391af927463cd89d08cc71b8c33147119b3e09f2331c66304f90c061d68b4283db0c0404f826b04c20e5c6bb8d65048633d46f78c7f0952333c59e87a10c721f0c2a4833509b22f1c53a81ed0dae1b645fd8c0c83db29d459e87c309b22cec6e2802b0e2207b4370883f1a1a36ba667c477168e2d140a1809d07de23d41e9430180160c046dd86e3095237ba666c243072d0c066d78b3d1bde12a418086c30f8215246214c7f813e09ac1308d770baa35925c3cb3b1b8a00ac5c347358a562bbc39a43019b8a2cec005802b0e210bf622a8c7e84133a84751830105fa08223a7c6430e9d1bae32186ea8e9f1f0c3a74cc9861a37c261bc3ef186d2f765888bdc984b29d4612425980260962159c6190565331e2478b5314d6225a662c0eb1a0132e65a580eb07751eee64a87ba800f1ed40034971938625c465bc36f06ad04ee58e813a90db29d443682ab045532be03b8445171f068c5c74451946e11425c2ca751c6d1c0e238807b0e062e12655c2db1209328e0208d7299432cf447c8848993731946f6421d843a14da27ac8c309e9326631b8ccf06fe0d72645c28b10063442640c56317391986020803f0cc131ee5a18ad51319316e62d8b4698ef14ac4db89268ecb1d945f08334980729dc200889683ef2d0c56189d703ee08ac6018c26904b134c3e1899c8353276441281a9169d31d6298874d07992c7658e888c989b20dc7234bb7897e31225bacb750a3526be4d7895a950723845a349558c3a0a7221dc445074a10ea35ec51b1a62340c35e479586de3952111cc4d168108865a08c4d1b35087e321879484372a0c4aa822a800f088c110821f04361a94647800693932bbc664487b815a2edc3c8466595ca16da225c52b12510da64e48664849b104c2108a7509a221ea11ec44b049a0da411e47e59686) (ReplayFast.packedGroup 6 0x182408a8119168e1b3c56186650402275c46f88dd11c213143c181bf116a0abc37a8b09160629045218c09030e270c2eb85210d1e16fa08cc2711682132c59f81150c122eac185836f05162c1a08ac3f110ad04461b48111168e1b3c555411186d2044426c89c10012161a088c3690222322c60f814515aa02741388b3f1a220dbc01f83ef00120b2426c881b035a29a448f8115111e22a444688b30232131c61388c112c6254a08cc1190e1a379a088c11102a20da208ac9b306ad04461b48ddd167e04441b4800900a223a418a809d06de0dd41ab827107a2362c09783ab04da21d408a81c303f237245b94111967e01441388e49167e0da451d885b0c12215c1f881110d961b346394111967e0da40048a3b1036136416c836915aa2cfc0048a3b0c12215c4a1828b07e237441388d2502220da451d8dd100a209c4638855d10ad044642d88c106de270440d84d90f3602740ac866101f20b3423e89db177610444b2897b0222225452681cb01fd0b665aa89eb05b10dd602883d104620da40048a751036136442d89eb117d0da6138809d168213641b48c1f06ea127c5a386651ba22dc21bacb3f06ea2cfc6888287012e17a43a04375968e19944708dd114750da65a0809d0f3618241b48c6f06ea1b3c3668cd1168e21942558c7886eb2d041b5809d0a3a0da426c8b4106160dd44e085868a3b2d1c332820111c20d5224fc30b06ea27042c3436989b22d0404e8b3f06d21b3c36586cd168e308c70c881b13662f7453a888c86d30da45a0805104e2025c18585e91c3237442228d2486d32d1c332820111c228ea138cb3b0e760da459d8b41093e16dc3e084d90a3a249c13845b786d633a43d185ce893f2d041b48b3b0a3a13644e0849f0bee1cc42b28c78893f2d041b583691676147418584d90bf22cec30d8b4106d60da428e830b1382206c5778a3b0b6e127c4bb8bbb0dd22c1a24fcb3b0d860da4208851d09b22d041858a3b00a2270440d87fb09da17a4117849e8bf32cfc2fc883716fd17e640d89c108f629c4531860916822cec3618421113a23c43d98b69160e0a2c5d545b792e617e467d449f86d22cec28e861b16820dac18586c317521bdc63f86e9160d0da659d83690f82270426c849e84e30dac1858c7906ba159413843698b6e002459d86010759045640d86c31556136404e8aef06de014451d835711920c5c18a88e9197a29d4705888f0c2a166c5018741022a03ec30483688c032bf42db8b3b0d862aac26c881b074a180443a8a3a8c032cfc30087bf167518064788601138621d437a4601994e108423d8b1113c61802478cb3b15de24344784b6995962b4466345b795fa2d0404e85b7168e199447089f88b6f2bf45a0809d18f1157e5a385650ab6157c5b8882b0b6d2bf64ba8b3b10362bf2509c4db0bed1bde5da86f68ad726cc41b856a879722846df8894826b2cec09a83ca924f26dc2fb42c780820b1a2fcc529124d0d061a08782835b2cfc0288c7116d204660d681188bef158c2fc455d8c1226cc5a38ad51182250c47e845910610b662ae886510b6215c2d686090f36206c56a88c10aba22fc64e8067116a17dc50982d918112c4e10c8b129beb158c3988b3b103626cc5308a5b100a28f46f58bf89be7073c32a85210b7d28f63db8805043228f232fc1150cbd303e159820a8e8b133c2e687449127223c60788928127166c0494be9919a2fa26f8c3b11b1534fe73c8a8e81af2c1406b4b69812e0df45b4822490d32d0c56a8d3f10be21a231bc8010c6d29be11388b514dd1ae630a86b8912f152406688969bb33a347278656988f13040c64ae79d063a545ba46339bb6080c6ec40218042007c319498f8182031c652477981a2036c652401b8032006c3194665968e275c33246579c3639bc6af451d968e2b9c32b45059cee1de419e8c4684432d040d1839b04410d9626988be81af263c06b40f38a3a14141b240eb81e603ac3c049f398663e8c4f94ded86de0f441064de786de360a1dbc3b710ad03c607880eb16950f9620183a507c937964c38b96999f2bbc2948cce87cb05141f24d7f968e275c24986649a4704e411546f38de6319a35ec6bd1da529fe6bf8d22921b2cec577890c912f034453f483b94ee102444b44ab907623542554ddd968e1b3c5558b429bab050c2f44dbd9b8a36f459d4119823a04621dbc3b707bd374e5a18ad50ff22e824d3c243134e0cc2638c05118e137463678b0d08b9356e30f83c895632d1c1d28ab0843308646ad451b8a36311a685c557161a342a1a0ca8d0c5a0d026e5c93f1bf5372629681fa9b8f0d9c71f4dc192c6168258bce4f162d357e7408d5e9b7b365c6de402d9b2e00b2639c8b518e52fd65248dd4906b03bc41a447d8f06291c5fa847c9b7f03c4075865e9abf33bc6af4d898c1234b2505cfa30dba367c5054a698fb22d6241ac0eb0b49195e5a389d70cad07de06380cd01b607da088cb4114d20442413c835104d182e3058b3e9a17235c6c44b6d8f862db2344c0b3016a1a2267bc3a51a162d0a611c30b06ce308a362cb3b1b8a00ac3624cb5996a2cf258bce1b162e33da1f5c02b07d536f66e68dbb805632ca6dcc453089a2d426dac56713e22ec20b2ca6318b22a840b2822a9b6324cc0e44dab967a158c5fb4b0780ee2c1a1e4c3c91675368e16d87bf03e9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c117803718750d8e23b8b47167a2d040178e190aae0d8c0cc819716761efc5fe4363968211dc5a3802f1c322cf4187cb47074a11142198ab30a7a0c3c59d8af1066f1efc4d985570c722f1c5568bfd1832303440a8b9509be292438b8af70d3d00be59e8b3f16860cdc2ab8991106e00ba19bcecb19c20e5c6d7809f0b6e37bc3318edf08ee2d1c59e8b41167e0c2c25a844516863c1c40d8337032e10ec4168e41075a0a7461d86130162161c3ac8f7714150cde53a8b47088a2cec6fc87bf075a21943fa83a5033210e447683c106c50ace2a487c30b7d08ee4eb823a805f2cfc3d08639097e298c5db802f0e3a2a841bd42a194ea275c6908337148a206c15984b5104e124c2528c0f16b60a84115841309a212ec44789bf135a37a43ab8b030afe14dc35984f08b7f14842e585c88b4b13841564113822616922c3c4d106f2161a2dec2b10a7516de1cb8c348b63337436e44dd9da630cc773846485db2d141f382ec810b26dc460808487131aac5e9437389ba0cc2052c0a507120dca2b5c73713f9131667e85b30989157e1b7835e8abb3b9c6528d908a3b147444945399ce235743808c208a3b03ec32f44c5900e1312022c0451685146640d872c89cf122c34944dd961e2f4a265cee7131e364202ac243161e0152263c7e914521b7c4f944c588223dbc18e839507d912ae7a5847a893f3a343f18e6f15e90dde1bb880c88fb1e7c406447b8f3e3d8223cceeb0fd911967758f008853139c371400b80161b8a212c6e10dc510467d184dc87db3e8c29c439d802200340b8891f11221e321bac7d919ed0da6395822686b3033464a43578f3619aa0c9c19316510d0649a86b486731d0c5a2432f80260e72104c01b04110b6645b8b3c854f2c1c5a04271815e274212acccb167908f60598a22843f1f0c10f423791ae305a0f5c8751689072e05c88d083870c2442341bf8eca2cf20d6c6050d7106765918b4482e70fb411e415983461e4a08cc63d1211045658b8dd882230cc419c40e9938207ea072ca2f1462121205ec7c10a921d12037cb5b14dd01160228b4480ab09546c9404f8a8e1faa022c04f0012013c0228b470d9e2aaa022c04f15aa03943ec83af0762136402281451916309c02a80e50fb2013c56a80451916309c26c89c1118201bc35b856a80df2304645814510362b5459f836f007e0fbc42282c9123e1fec44789630c1222cc4e58e7280ab054440d89c1167e0dbc01f83ef041a0b2448f88c9111e0bfc037404581ca206c26c83af076224fc4e0804f0f162b543ec879b0c12054459f836f008a18243cd80e51036136408889c1009e1e2c56a87d91182216c2b188b5017a0444027878b01ca216c45a85631182054459f836f0c121e6c26c83af076224fc4e08ad50fb209c41f88a5b14c203a445a856310361b2c668820f19f62c6c0e5824500aa2e82074c15901d20c5c0d7806d0f2214b42df819d0b7903a659f881b075e1f642f48171045a00d448f82270592223c232806e817b192407c80bd03960564365820e808b08346f6892f119232f4211842910ba00d417f80e9167e0fc460382c9123e05dc0b9804481d331ec45a80bc80df22cc165405580823072027cb41022a013c5a0836b01ca044413884d9075e0ec41858dcb127e0d6402a8a110bd20eac13d852d0c5501560888b4106d6013c18581ad01ca0ebc1d8893f06b2372c26c87d904e21e6c304811901ae2134531888b054a3344037815700aa1e3402089a480df17a4037822f0f922c2c492406f8c121e6c1d78b410fb217a41d5822f00de09ec45a83410a5a30245208a4301d1046608880e5075e0ec449f8b4106d60c2c1ac84d9009e372c1388b3f084a17a41d5827b0a5a18aa08acb4715ca37442af86cf0f362e72074c5d70b7d013e0728111009e1364074404f89b21e6c5a0836b009e2d1c33286cf11c206b45ce40e99106298c304881b0fb20464074881b14c618245a0836b0fb20ebc1d8830b035a1f8406b8733037e11e41a040e9968e35fc2d88a0d01d1013e59f86090f36206c0888b4106d603943ec83af07620e941858d73127e06b4087811506ae2104027897312c620fc66881c3112607ac5658ad1046e29ac4e08a0d039617f415382d9044d08de1a0807b169a1c220f5ca6b13822d0403b8bab0f061ddc1458a4303d628340e5832f0f6e2c4c153823686af04540888b41061603941b581ad13821f640e1842085b3149c2e242378a3208da0e5c81b13822824455885e83872d040e18d5105162c1a0e1c609168206fc03b8340837f27045238df3100904560888b4106d60c2c0d680e5075e0ec449f8b3f1ae60e94304881b13821f6413883f114b6298408a8841009e20fc66884111956247c44781bf006a06344568a3d120906fe41f83a5075e27043ec85e9075608bc6fa8cfb116a183c6f94115821e06b440d89c116821fec2108c0702ae05c41d5806f04f614b42df8bf9039e1edc3f88b5304320a2c494894b065d039608a8d6f01c906b62b18d9481cb273c0724119938211ea08ac0e50c721e6c6c440e5967e2d640d6811900120454304879b0f162b544c68cd1119e039472f41ad8232002440d84d9022a18243cd811113821e2c56a815914ea22344c688b5119e02f4072886482b3144c290870b029616fa08ccb3f16b22d0459f81110f36) (ReplayFast.packedGroup 6 0xec41d7831f0c4e11144cf8b3b0a56187415a817d03ae01ec24d417d84061d2a06ecb3f01ba039c59e81b30f8623144cf8b4310062b042c9860113ae15245a28ae5036e24e40be883d048d05f60be83b1075e10ac3f2831f0c4e2ef44a28d21177e29cc48d89171cd505f6462899f1686200c5608593127224d457289d70a92196c51b830309e239ec3f28799161219f206ec0e716862b0446289d7168a2cfc4cf8803167a15240d9844501ba2d0c59f8b3d0509037606e81450812301c5d08cf3197e30143d881d500f6264c4a240dd8f862d145a18ac1118a275c4cf88030a92390448981b701ba0ec41d7834f0c4e25141158c670efe3484309817d13520c9a06ec2a1168639044eb81b7158223144cf880312261f0c5a285490cb60fec18181c901ba189a193c11905590a8659d86db12a1091e4268c8281cf2cfc4e78b41054213945788b4501ce0ebc1d887d9167a15245a18b3f0f8606dc1938b3f16862d0415084e515e2091c07387d9036e2cf43e185490366014c31384c710be08ac3098578864f0d3c4e08a750566348455c4053968a0ebc41688e3064e13941d783b102e60c2c222882d0ea631ac2f4839500a61e3417e84c11c1a075a150cb411c822d1407383af07621f6459e854916862cfc3e181b7050a0d3c4e082b30bf22ae2142ce41161a20f44db884d11ae32c42248879156d09e65238d32848f2cec1d68b4283172cec30e883d09f9039e5a08b3d167e2d0c4bc82a1168214bc5f68b4312f2275c5788b4503662cf459f865b07f60c0c3e181b71a2603762a4844517da189406e8e43028e064c0f287b1152e075a06ec455089e25e40b9830b16860e3c06e830b071e338c5f68445000639ec4c987b100f6011c0eb828505fa0d8471f40dd8456148406e83f5136e235c426883d0892138c61c40dd867615441a782fd16a2039c06e8285048e09e40c580468a5f2d044bc8b3d16761b6c4a8450591f2229227ecb3b109a13f226ecad30455131e4db897c88f30f045a0430394ee34820d9c47703661fd45a083c1168506ce5a183c1167a11dc5a0830b09ca2bc44bc87d90f422d0c59f84bf0c722d2c18186390f422cfc2a481b319c606dc3e1819102c90c0e0178a750ce6206c5bb41b3967e298c25f83030ffe06ca19ecaf1177d02f62d98f571cee0cf45ba850508f2131c36f8713017a3b2c26e451f89e22d02275c5490f4235aa23dc54908f513162e68b6e88f71f0428f439587160e521ffccb302290fce09b8440876b027c214439586c20d7a1b1c5210a2d0d3e1c787530aa106ce0d98780810b021431243378fb228ca187cd770bf90be6670860e84e7338469441f3805e2cf2071cd4f045502f67ab84c4805f00bc5a183c1017a07cc556802f1686179c31c83ad0f7e11dc5a38b45074a09cc1d68a751036287c30e8aef05f2299446180e310bd09ce1d68b47032e2acc1e683ad032e12b45ae8c531a7a08ac4cc89a30a4624ac56f8aed0e4e169205ecb4303e61efc23b802f1b5e33842db8db7168a0d3c6e18dcd1bde0c3c6598ddb0a9202f41398bfd101e1c3c68a430f968607cc1d68477168e2d145d38363066e3b2470c830e866f0d8c0178477168607cc5a283ad168e0e941ca8f070b7e23042758336872b33841cb8daf013e16dc1f48d9f1bb20d8c7468e4f0cc6127c29c8b45168607cc1d68477005e1c4c7bb8b47074a16fc76f865b04ce378c7a283b51ece131a1b1cb4303e611dc5a38b45075a0e940d2865b14ee0fbc297834f0e82000417c42b9857216d21a7c3ad168e0e940cb85bf07e50be61d687bf143e320447641f38cae18e43d08b430bce00bc1b18477168e2cec0cb8b45074a12b462d84570faa18b46298443080a0e544c589b306920d3c3eb8d3d154217445a583f114c2296c29984c118560ffc164828b05f227b40f9844715510e5667083971b5e027c2db83e9085236dc45c835b093e0d8c23b802f168e2d1459d819718b63b242a387131b8a373401586570d5635dc6b2845f0b8e1a846ec87eb1e8a3b7c514833f16863a347838c331e0e3ddc5a38b3b1e8a065c62d8ec9005616cc23e8411063a0fb41ca8f6f08f63d2c5af8ee71da62b9c6788dee8caf0d8c23b8b471676065c5a284050b7f0fbc6cc43638c720d8c3d0837b9cbe25ec5c14363968a3b7c5a185b314ea3d5c67083971b5e027c2db83e9085236dc45c835b093e00bc38984771d1a0d8c76f8b430b663d5c67083971b5e027c2db83e9085236dc45c835b093e37146e68b3b005600bc3898477168e38647648def0a8e32cc6ec837a86c70d8c2a487c3139e059c2df8ec91cf232942a38cd91c360dea319ca7b1a4508fe11f85008c1f33d459786868397230c0e543079d1a367c66c86571c3632cc31983068c032c0c44242558c7209522fecd650d5634320e5c815039517e653a89d71a41175e53a8aae8b93186461244f1879a21c221cc9d717e90d3e41b8a6310061ff462c834f08250f0659f880314c62602017cb4508ee2cf45a18b41005e0d8a1bdcf771e0e3d1426343638f8615245a38ba70c4e16fc40d8b3b10be065c09dce41177e25e2017c477168e2d0c1b1802f032e0eb459d402f96860d8c59e8b4108ee2d1c0178e19088a0c2c40d89b317fe29d421a843315e21f6414e8d210c322f445fa8a490276179c64b8c4d19f6)) (q (ReplayFast.packedGroup 6 0x1e6c46086b70d1e2a1c2fe822a8d1f036c2e8853906ca1f6466446898c7221cc2b18841107e25ec68346878c721f0c6d845d38ba62db20c5c18b168d0fe65a283e707f21e1a341c5631661175e4db84d914ea206c67d88988ad715ac4ea4421937613645d78b3710222bfc21085d713b909ee117827b0a5a18a45e88ba48cfb149c477467394ea287c47646719aca358a1b2c6390f8624cc13a885f1542374c1b283ba8cd708ac5508cb8853b2bc414e466191821ada32fc9b31a99183e6e28b3b0c1e36ea234ca6308d2104c2d7c4bd1ccd132e444890288cb3b246af8a8f1d922d045148465099616ba32bce1d0041119e2db8d7708ce1aac6c3463797a203cc4774057897a015a30bcad5130e200c56b460f9a0a35dc6b286ab1c3a361a301c7131bfd112e245844a850b0a145a343899aca09846ec8cb30712274a142cac3050918063098a470d461f9a1eacb5710be34c41ea40fb9366206c58e80fb0a1233ea28ecdbf0a3917f61d9874685f32d1c31d88c5158e1d8c17c82848bf3206c07a8d6701f5169e5a086250b4d17763048ad5168a20041d9894310ad169e38f85a68b8f24ec16045a7879a0b02227ce8d1c9e113a1f9cb410a2a15945ad8d4b07e501265a38b0d13ae2334560885b00922fa22d1c0670b450ad64c582b4840b367c10243fd87fa2112077cb4500a60fbc0a2891e80df1e842ab898b097213ec3aa80ef00dd08fe606823f044d16964c58bc710ca142c1cf85df13d213c2288c557131614443448c15029e154a183ccfd093108166ec8205060d168e5318c0480170dcc005459d84d6002a24dccdd00150dce1b98cdc8423126c66e402d87ee3222010c02d1b762fec673401b8042006c1084597936a1da22c0c0c10d750fd61fa8052822715fc6d6853681f720d444780fb022515f65a08ad50c6d15e64e089aa8aab1d3c45f455196822b5469083ce8a8f26cc5ff42b58aaa0ad2227ce8d089e11e47378a8e86c7172c1b145459b021af229cc68317920aaa298c6b3068114be6bb834c89fb3c1c2a28da489e32a84390822a848f303412344e38b4606441c3835c898739e46d0432f801a0cba1b9c39706e616da24dcd05199a29fa24ccf6f0ce1124e7418cee88233ddc20844799ce21fa2227c4c30fd104460888bc48893365c5e240858b9a0212106c36f04190b0655f82c086b30d645a040dd95de0372181c401060509c605a8270887b005c6f8442b86b6127a20fcd9f0cc6127a1fdc639132a26145a984e114b6069a1fac855109e16721f9cb4115aa34ea1dacb41131623042ab80f51a79038e0718b40848f091c113439596822b544658cfe86c31344447434f87722d6c631433b9b462eb2037ccfb00dd0c9e5b08b410a2a1e740d38b4b0b5a296c2608c7505810ab66d182ac86432d141f788e303390c265a388dd13be159a17cca9b0daa1b4c5cc87f911fd095e3d586090c42343c02982570eb20bd462c86030b5a311a134c4d304d10b062d387b8842b0a1c10a42b58966255a150c6a50d521c9202ac0550b6d0a7e53b8c06840b08146594285968e275c20f413996762bbc09c8a7708121cf453e885f163d00be5a283a51922160401742478c2e15da029c24700a6065c59d8b3d0f7e06642a48bfc848f11dc5a3423b84762d1a10fcb4715ca275c56088c50acd014e0298b4708ed0856184829e83ef04446e6417d8f5618241e140dd8d861ce430a8aa280a72cfc5a1805316c2037459e86af168a080c0fb8c5a81bb014c59e879d01ba2cfc5a1817d16122a7454a8b03104e152410a8b3f00a62d1410f8b4316c20c2c21d4215981e206c2848215176105f60be89cf167d05f659f8b4300a62d844bc8b4300a62cf410f8b4501ba2cfc5b0830b080a09d46878247071e338c2a4879d0fb20ec41d7831f1c7e1d4c4bd896f12ea21340be8285045606dc5788435064238542f488e3045a24c43c68227098202f2142ca67029e0fca123cb3d167e2d0c0298b61168a152444b87c30c4e08ac4bc8b3f00a62cf45a18813112e2d842a487c30c4e217c7208bbe843f2d0c59d83ad048e2cf40298b3b16862cfc10f87f4849b25ec4b7824c848f2cfc0298b61168504965a08531024908562bf8214843f209c25a871b09261b1c105420394ea206c69086130fb21d1c14e40dd967e03744e741b38c7a26c2092cacd0f5d037606e8053024a2cfa0bec17d167d037602980dd167a1524367890a81bb2cf4029821f0f862cfc44b8b451682152406e830b080a35f42be8a250c7a1b346688b430fee000443288ef103206cc1d8831f0c4e217c5df8a8d15e22bac56e8a5f14b2350c56c86f283672d0c687865b0b1a165c3ae83030bc22dec2ee418b887a113c21a417d897626e44a787a881cf2cf43df878e81bb2d0c0298b3f01ba2d0c59d8c91075903763d5893c817b142424c405380a62cf40d98b4519220e942c0802e80a72cfc4e780e7167a2d14004805308f22d0a029c0dd168a3d144bc83af07621f642728af103660c2c73b8ce1072e36bc1da809f0b6e0fa41608db701ce3ddc59e8b3f168606dc05e8b3f168603742728af112f21f640738b3d0f8615240d98b491182062c4db89c51502014c59c881b176102f6783831f02fa00ac76f873b1b8a22e46e682f915ea1a847408cef1aba02f46788dee82fb15243e1830b168a) (ReplayFast.packedGroup 6 0x20dc4d9881b09be227444f8b43143e035c29b83a081cb133469a899c81bb2d1459f874100fa245204dcb3d168e1b3c5868bb501ba105204bc09701362d1c4708b3d0cca2d0a06ec5691711026e59e804501361efc3618b3f012e1e6c240856512e20c641858b410c721efc57780dd1266322204dcb43167e2d1407283ef0136025c0c182c7012e026c0728b3f168a00fc5a083130622182c16e8c3683072cfc5a2837d07de00fc1b78317062a24fc1648c3705aa32da072cb43167a01143e18f4503ea3b7c73c8b3f030637bc6bb8d6504c21aac5e985b11b3e2bd43cd8639168a026c04b834711921c4c56a830b1d9200ec2d9868f12660f341e7827515aa18245a283a5143e285431780e5128e31ec5078a27117d0f3e7ab83cf167a011431c87c312660f3456a879b1a2e2e0c4db83650d6e15645828a870cd616e456e8801077613844c18b96879f33d43078d5f14520cfc4038411063a0fb424c8cfd18663c1c1e78b82868f025c1858b4083eb2cf4367879b0a922e7204dc097167a01140fa809108ba2d0a048c315062e0c2c5a28b3f06de00fc1f78d11010e0ecc1be8c3705920a4449f8091052a32dc1a3809b081d117604b830b16822cf4022863915aa0c645a287c3138229d440d868f126630c417f89c71aaa288403341f5928207d2166ca2905990b5e1358dc5167639e459f85b113a6107c10282d6876716fc5a241f596860ecc0fa8b3a85af013c51482d6885f0cfc7738211900e396410843b3812e0c2c5a043a1843229921becb45076217ca1b4ca75167618743df86c30a7615ac1b2cb0b0b2d0b5e36f82cd986609ee403821199fa061e20882cc812f2cf404b8b3b0f7e1b0c59f818706de0d542b28c42830f025c4a08b3a812f2d1459f827b06de2cf404b8b470f86061a04bcb3f04f60b5c1b78b3d008a0d741aa8a3b1386028c05385e90f8618e404b803f07de28dc32d82c91c0613641b44097812e09ec59e8b3f06de0d5405180a70bd2011451d87c305ae310c3898e79030637bc6bb8cf5042234143558d651c3a11246cf8af50c721e6c7148dbd19da3b7c6b8875d06ca1c6423c86cb033224cc731835d13863c1c5a18f450d1e182436f8a8718be0ee461986291452148470d8db304563b2417b81bb0636250c2d44369915226aa1b2ce791aee33d41088d050d5611246cf8ced0e263b7c3e1835d13863c1c746844f14ea13640b38a8f0bc6329428d8a2918660e0462f42d786de2cf42b2835484f709ec5a242cd89320fb418e42c7967a1e2c42d88f9167a1e2c4db8563008a09d459f8a751036216c67d84d90aaa0abe1b7865084ff2bd46cf83ad0b6109ee04b8b3d1686087c56a88c1167e09ec022879b0c12158c4db8b9d055e00fc1f7827f0fb20ecc1b285130b8d0abe59e86390f8624cc6d58b4315aa230434783ce84ff18e43e18933146e1d741558a8683f3191461641f58c12250459e879b10b6382413a8ad514ea151c40d822719a22794286827f07860b6c0cb852d074207d43d281f884f72d1459f827b167a0abc01f860b16860bdc13a82c70d9a175a163cb3d058e1f0c3cd81be858f2cfc13d82af007e182c59e83ef0c8e0b741ef42af812e2cf4022879b055e2d1c5e18199136e17f2157cb3d161a32d213dcb45012e2cf45a1885b04f6151c668427b967a025c13d8b0d168e35245a1843b12821e6c31c81bf05b6216c13a8ad5168e29d43cd881b0a8e089c27481970a1a09fc57883c30a5a35b45bb427b96862cf404b863904ea216c5dd85470e7d025e5a28b41167e025c13d8b3d1682025c3e18b3f06fa061a13dcb47055e028c05385e9088a34920c3cb3d0c721e6c0c38354843b2bbc0184097967a2cfc5a0837d012e0b1c6a4879b0c722d0c13a821d07de2e34145828704f61f642b18bc30d9a135a13dcb3d008a2d0c13a8639168e28dc2c68bab19221d0432c822f085e1f0c2b189b712661a642698bd110ca279440c8bf4843b2cf45a08097058e2d0c5a3845d043a2cfc3ca8096843b2cf43cd8bc30d9a18e46d583b1075e1f6413a8b3f06fa25ec4ba893f150a0b3459e879b17861b340cc86391b562c144e289b70ac609d459f8d4906fa09ec5dc8af10a5a2ccc31485170ab2202c1b481cd029e2a84145821d0cd2251c67c42cd8bd208b401a836905162f3c16683d705ae1e3222ecb3d16820b1c5a384451a490b1e6e88b42812f2d1459e8b3f012e2d041578565058e2d1c05380a30bd2111469242c7967a1f0c6b8409788ba25ec59e845d161a2d045f08b471686025c59f89b310362cf453a888d16860df431c879b0c12310c33a82c7167a206c53a8c43136622343458b43163a151c13a8bd105161a24079885f06ea32a473042c79a22069c33485ad058d11765a28b41167e1a845a0845d1686025c59e827514ea18e43cd881f1a921d5c40d89770ad22eec10786e90cea34440d386690b5a328a344c54710ca23fa04bcb3d008a09d43668cfb03322d1c59f8a7506fa1a2404e809706be206c4e18d79111a2f4466884db12f21ba42f48bcf006a0f5c04c445d968211743508b3e88bb2cf4367845d16851a8659e82af0c722f5234fc9c3071e14ac64d40318ac600c2349c8d717760c921e7cb41079a25941e78b970a262c9a231ca4b08c51a3e5a1879b0c72033434745fd8c721f0c4998b430c12))) (q (q (ReplayFast.packedGroup 6 0x6ea0d8c1110186014c184837d0386078c3ec81b10cb5078e0618309192229d469041c38612030c029811106fa070c3ec81b10cb5070e11588130612030c02982750f3a04441be81c313222f9442c884b10a611b405e880b054608b4245839b06ce2b6c14384148387030c0c38308837712ec05e82c68363014c20a82e30385061e0298b4506fa0c2c1b38415075e140c32d4111967a2d0c088854b0186014c18489b7160a2c2c3e18b390c4e32445a283ef0c7a1dec643811907be295465083031c4a206411587890cfe1fcc56e862b133a2a3448e81b115b104460618309162a065c5a18c910406030c2a58053061217545a188490d9a04440dd82750f86189c5858b0519221e240f18add13ee061c47f41e3962a065c2a589b7160a2c2c3e18b390c4e08ac3c48af115ba061c66887f30f9a0c2c59941bb968609d42a589b7160a2c2c3e18b390c4e21243668111151a078c303822b0376175a0f1c6fd0f0506c60f0846a830f1f0c41284d315b2078c1dd41118186014c18488490d9a2c540cb8b0d16860df43ec8865045a31a2061cb43061204440d88b41167a030c0c3838f03ee24ec28a87ab15aa33942a680d1018203345a087c30b4e0c6427141f78c722d043d58b4500a60fc45b38b430966182413a83b918f60fcc0798226830f04445a080c3127606c459e86390a2a1eac1848b450a921f0c3ee894d0b961484528836309c6081c4cc871f0a861bb437782170632138413b82c081872c540d88111168207dc59e86390a2a3b243d580c3071e061c2b287751a96095c08881b116823b24061838f03fe2d0a12bc6a7198a0eea0c3c11116821c4c0d881f71bde33841cb8d650662334c6bb845f0d5611246cf842906b614543d589f51cf22bd47648b3d0c7238a46de8d5f009e030c1c7830903fa28547ab8f0709d611dc2b9818702222d040fb8b3d0d1e2d120c3c1871e8e1b7c76f82cc83ff04440d88b4103ee2cf40fe86390a2a1eac13a8ad5030e0aa4351860109de07c452d8c0109820ee41608327088e29cc155418796822b54184822b079a314c400831906e1030e59e85490e2637bc67083971aca0cc466981f71aee117c35584491b3e10a41ad85150f5627d473c8af5167a18e47148dbd1abe013c6e28f07061233d459784eb0f1611dc1a685730a8a180c6198381018628547ab818683fb18e45a087ab168a014c1f88b67055235645a184b3045609d456a83b918a5061e27e8807030d030e3d58b4500a60fc45b38b43018621a20fbc87d1679044659e81b100a60c2462789c31bae153470c83630c720c245a280530362375c70c8b2f1aca33841cb833119a633d408884291bde367c1ad854d1dbe352478387ab0e3222ec59d8dc503ee36343558b9d0c4236ec29f85730fbe2d0c7a28f571a1e095c73c8ced08f21b7c4038411063a0fb424c8cfd186628a470d851b1d96360443e852e83632cf45f08b05161606c45a0851513161d7c5a186391682230415a898b0a2a1eac304839515aa1794668870b073e0a8419341b1967a2f8417a8b3d16862c2c5f083fb12822cec5a28b3d161a0c240cb82ef0b2a2d0c13a8d490f5618e43108b0517c2217c0fe83f1034e2c942788bd1102607fc3ec8bbf128e2a3456e86fd191a2ff40d882db0cee37aa0ffcb3d0c720c246a487ab0c4213c4409885f032e0ea45f687471a6227641ab41fd8612014c5a28d490f562cf431c862112822cec5a1885f032e165468783df07420f7453b83030f120ebc1d88cc104562bc430f800510622dcc00681fd03fe17641cc82fa85eb2cf431c89b706c61eac6a48621167a1eac5e186cd168609d46a486fd0de20e84300822b0ca6175a177cb4505de0c246a48b3d0c720fc459287ab161a250459d8b430ba20f5c3108b0b17c2065c62e874717860fec36688650f110bbe59e8b0d17c20e845a18b0b07f6250459d8b450612065c0298a151686343c59e86391a921eac310840f085e2bc46058831004a063417782f50bb22dcc30f8a7506e910be3d58b3d0c72188442f881b176110561858dc687f7143c59e87ab1786172c290894d0de2001c3e3894907f5103e5a287870e8e0c0c3c443cf9b2210ba1d0c7d90612250459d8b43032e1d1c5e3881b156e21921abc7ab167a18e431081a7164a13c44f288130cda28d2184cb3d168e2b943678b430cca2b0c18488df19410d1e0668580862730cc13dcb431e8a295c13d42d5897a228a06bc0d712822cea06bcb4501ae26dc59e809716860b5436586cd0ac601144778645104a18a42698137043329d40b3821885ab2cf43e185631885035e5a18b3d0c72025c16a8b411182261c4b680d70df62d04460898712da1c1c0df41df8a7a092c03b844503bd0b563d189b3012e20dc04e8b3d0a8e161c53a881b05aa2d0c13a863713fe217c3098ca906ea398216ac56916860b1e13a88ee8537209c5a140d781ae2d0a108c1151a06386a0c1c33f0421035e0c18b411182025c4c38b3d008a1f143da8bf304ea213406b80d50536185c4018ad5177623bc2b78b97084e12c449b8341079a29b452c86130d36037c1ab41838f46060a0efcc69023a077c0ac4219906e26cc20988f283eb35dc3384183967a025c3da8a7510362e4c34588371366137c44e889f03062d0c06b821916ed060e59e80970f6a1f1453a8b930d16) (ReplayFast.packedGroup 6 0x1f640cb809a808736440218d3e81372d0459d84e915e22cf45a18a75040636a45e540438f422d0c531826f110612fc0e8822680172cf42a48b3d00162d1c23b400b8086002c05e879d00a62d141d286391c522cec22b8b410a2a2d0c56a819701360ecc32d88f7078e05f45b9409b968a002c1d280bd168203cc3ce86391c522cec5a18197095a2b5450f806707ee0acc5a08ad509e221b41158aa114c21f140604043801603cc05e879d168a0e9431c8e291676115c0218a751682145440d81cd1382136429c8197111e199c25683bd1575002e05e8b411036002c5728b891ae22c0c5848a9d0f6a2ec40898b428017010c05e8ec901e637bc7ab8b410a2a1e744fa8e790c7238a467083970b6e2ecc07d8d770016367c215809b0e262d0c7a285b301e903ee7468d9f19b229d470d87790566355207acf07009e351c7838411063a0fb424c8cfd18663b7c51440f3968a014c07983e50c720e9405e8b410f3a215c5a183f115aa287c30483f7164a1e0c1618c7b143633442bb89e1044d03ce5a18043075a2cec53a80bd16822b5426c8515168a026c3ce8053103603cc5348b59108a0df469083af02f205d407381430ea60f442f483ab0bf22f9c6a980830792270c3a883d5026e07ea079c0bd1682177415980f281cf29d469080e7039a2f2c4e0885f18a6248424e40f38bce29d40fe822b1826215a073c9c1068d02f65a180530136386423b830b06ce02541b181cd10be2d1458a881b032e04ea04dc09b1682039c05e8b4281cf0be45a140bd967a026c5a0851515aa0e540218a750a8e206c3ce83b519a209d4303846f0c261abc523818f07860d3c65481970a5a18e402e82ac8137152c04d8b47017a010c2a38b99107e397a05ec2851685026e0218a75167a1e740d8868301ce2d0c02181b1017a2cf43ce8a7504ea03ec2a38bd10fde2d1440d809b01e61b3442f81bb06ea32a40cb853c8137010c0d88b3d0f3a29d413a80fb0a8e2f4434187ef00a62d1404d83ef1366206c5ee82c70d12089c1b3828b000206bc07a8a4915e2346c41840e7967637e471480e70c862c1407d8bdd06d106ee33f868b037d06be5a2805318b606bc19040bd967a1e740218a7504ea03ec2a38bd106ca026c4d9881b168a2e4c446889308ea083c6b08cd10a1203cc5828961017a168426081cf0c1622a411586970d5a2b2c0c741b1967a1e740218a750a8e026c4d9881b168a2d0c13a8bd101f613644468475041e1c3466880f306ea1a0434681be834f2d14029882d1ba9026e2a5809a822333046988c7c81372cf41598b43167a1eac5a2809b1a9218e4310894116760d943f78a751366206c42f81b102220e9450f8c5b033234745fe8b050f6a1a2c33a8a651696069c56e84c10b5a14cc458897b180504460218547167a2d0c13a8bd112822cec3f7809b0616044441f80f48363010c53a85471366206c23a888d12f63582088c85f14ea206c5a289e50d1632a41ba826681eb29d44ec88091525010e0218b3c81872d141d783b10191030619386008087010c2a4863917ed010e59e8549168603d418480c300a604440a78b4112762d141be879d0a1e0fbc5b08ad504ea0304064838f075e0c5464c865b0516010c169828081832d0406880c1019a172c2d388250771053e02985491c32313c092c9c306c5044607a8be10f3a143c08841198f86131a088c96512de25d42d0814f026e110207acb430222030c0298309167a1e741be8b410a2a09d40928119039a0324000831516b603d208cc0c300a60c246488b4507de06c40dd8c87023234820ddc1110186014c1848b41167a06c42378613024a32445a283ef03c206ec3ec83dd19762a740e141e18222030c02983090baa37bc67085b71aee2d0459e81b108de16c46cf86b1024a3c1c0058b611cf212a4648827f1eae1c4c76482731b1a36f46af804f1bde33842db8d77167a11bc2d88d9f1abe1c4c7a286df04f630cc76f8a2881eb2dfc1bf80f48193014c5a2831f019232ec01441cd8a922a220e1cbe30fa6206c14e41bb80a632445a2837d07de34841818a3707be0ebc65d831e83630444061805316c22cf413a8b4115aa14545a283ef045636cc1e68c5305ee15f446388c307720e1c47c8b5b09a60b244378722824b2d0456a8b610186014c1848b3d0f3a324428a8b4507de2f844c588c1074e33545828b0b076a0a3407a8ac50afe073449c861300861ab417b87e70e9a0494536855113d208e2088cb430186014c1848b45022238646eb854d167a1f0c3138c9107de09d442f81b11d9606ec3228c8702320ee44348d21198207240f88db30cfe2b7457581e1153d06ee0d88ecb0a2a030c0298309168a044470c8dd70a9a2cf43e186270f3a2c541b3830b19220fbc0cb84a10406217c0298b45045636cc40983f505ee0b3c191831b067a10d20d8c0c300a60c245a28111189e0fbc0d8863d05ce0f7a0d8c309018604440298dd7167a175413a8e190a9a1f0c3ce8b15165e35dc67a8edf1bde3c1c670837319223d5c2db8397032e12844248e290d9a371436e87111e8a119c6cf8bdf0fbe080c0c3c7c30c4e15cc3ac822b0076204c36f880708220c741f6849919fa30cc5148d5f1cf229d45888e0682232cf45a1879d0222030c18481b1038619140c389910375070e061830917c21e740c3899115a6)) (q (ReplayFast.packedGroup 6 0x2d1c47286e70ecd00be017800a8137090c6bb86ab0cad01be5a0898716862cfc40189ae8097055c025404585161ffc688404396820dac153402f808a2cf2016c477167a2d1402183a50c72002c76f8b43143e37bc67083971b5e027c0178d650bce335c355866307d2367c04d8b411d921c4c0568d7703e6117c317802103421f7c01d802d063201bc5ae8b3b15de1efc2658c8880df2d040d083cd1e8a002c3898ec91bde2cf45a185b31b5e0b0c28f89ed00de39e43fc8f071abe1b7c5148c3308fa104418e83ed093212ac5af8ee70a8a1b1430d854f170900b65a28b3d0016010c017809b16822d0c1d280ad03e618bc50f81a10f42179c31c82670a922bc422b8b3b0f7e00b416c83d909c60b0a056cb450086026c5a083a503d6099c22b873b1675026e59e87a1168a010c1d280c10fea1f3c0cc82d91675020e0e08b72805b2cf43d08b430aae02f4488896f0059010e23b804280df2d04460898b1686015606680d101c5010e0218b3d001607cc6f78ce1072e36bc04f85b707d2367c5a183ad167600ac6e289d31966198c3ef80ef00aa014c037837d01e501be0058b4300860eb459d8f4503e62d140298b3d1bde33841cb8daf013e16dc1f48d9f005637144e98cb30cc61f7c077805501360e3c0418b410e263b241f78f570b660df40568b4100de2cf2056c0c301ea2dfc1a987871abe02c405680e680df2d0c42d86390b9201ba04dc08316860eb459d8a7510363d5c029837d01e6026c5238d210c261f6465482668137014c5a2837d16821c4c76483ef168616cc7a2809b0192030c07a8b7f002a00443c380e71abd03ce5a280531976347a073c2e3057239e204dcb41131623044d9809a80ab2704253852709b231140e6800b16860acc42f874f03e6020c5a08053168a0fbc53a837d01ce0c6465d83d107be08b46c2803705ba0b846908a2d05920dfc02a40e79382129c293874f056615240e6800b03e6020c7648b4114ea3d5c7a280e70fb220a4133816715e23b7c543818711823c1a073c1cd16860acc42f84d90a922d041d68b3b14ea206c698890701cd020e5a183ad1676065c5a2805312f2020c1d783b1082a0732077cce1072e002c6d7809f1bde010c2db866307d2367c5a183ad167600ac6e289d319661f7c0f98b3d061e179c678849301063b241088b430bce020c5a087131d923d5c2d980f3063203bc07d8b4313b627645a086390bce262c5e38511044e169428589e70aa624dc27840fb9e8a03d2077cb410e263b245a18f570b6603bc7a280f481e72d043898ec90c721e845a185e7075a2cec53a8f570b663d1407a898b118226cc04d80cd0ba234844f385a481df2d045a18a751a420f3440d898b178e038c2f28a451b4e2004235850b0c3221bc3e8409b96822d0c1e68ddf1a79020e5a183ad1676065c5a28053018239044bc82030fb20ebc1d88789082a04640a74043808611da02fc13f07a1010e5a1881b00862bbc4aa4055968636cc69e822b0caa229c38a404399c20e5c0058daf013e10945c38b3d013621f46f78d9f08562cec0158dc51e8a3a3402a87131eae2d0c2d980f31d92020c07d8d6501de2cf43d0887d00162d0c42d898b1382206c18c82ff168a32f467083971b5e027c2128b871bde367c21587131dbe00ec59d802b1b8a3d1474685b31aca0cc44e98cb3022a28a40c18ee7020e0c5c18a83191676065c7468b4500a60ec421182d100be130450c84fb0085041e2cd82c51cf22a3c6c885d1194903be19880f513a60ffa041cb3d0136015459d80f31d9215246708397001636bc04f8425170e014c43e8def1b3e10ac13681970056371440d8b451e8a3a343898f57168616cc041809b1182015435b8b3d167603cc0cb805310363d5c5a28b4309d6217c0838b5914d2050c07785e91a62356c51c4107967a13ac460898b19c20e5c0058daf013e10945c3887d1bde367c21587131d923b7c01d8b3b032e00ac6e28b451e8a3a345a185b31aca0cc44e98cb3022a28a40c18ee7020e37bc0058b3b005636bc6e28ce11aca0cc44e98cb311821adc5a18b3d09d6217c3d08549032e3a3402987d902262bc402f89071432168c261411390362efc5a2410790ae349c1f88c530ee22ef2041cb7f01ea0dfc08a8cb313a60cc46258d651ad621fc5ac8a69028603bc69083d5010617a207dcb4500a62d640a188e881e7014c18580f31c31015623b800b167a026c43e8107167600ac6f78daf165e338467a80551b8a274c6598f45072e027c21283e91b3e10ac74687131eae2d0c2d980fb1d920454027811301362cf443e87a106f5044e78386df100e104418e83ed093233f46198edf145103ee59e809b020e0c2c2228b3d16862cec27481971a4a03a457887d90a42080c07d4107938215245a18aef0a9e1314398847b09aa219413c8d3910ee36ca07dc1cd0f1103ce46084451382206c2748d2505fe11643ec890111fa2d0c2758aa6813711dc59e8b4101360306029854d0aae375a05ec8d511b225d4630409b9686026c577881b12a9026e5a0844506162d140298b3d16862cec27481971a4a2bc43ec83af0762026c70c882d034e1d4c1688c3b103610c41bc84c1045a02f446a88d912ea257c5e888b5091a167c6248cc302b6041c69b40bd96822cf45a18a490406179c3c4409b968211141858b3b1a4a) (ReplayFast.packedGroup 6 0x8a42b1808705d61ccc2768c07113a2014058401d968600a4017824b003a2e6c5a0805f003e00a41258b43003a10f40a2881b13662d04460806f168600a45a08c8b1182007c0a2881b13661f644f6893b00e205140148833029620dc4c382eb03120f7a038c04900e2052c41b898711d6062442f83cd123e057c633406f8e1a35bc5aa859b16b222344698b3f00de136c06f817d10ca20cc50b4073903600a45a3820111ae18ec37286e7094a2e2c3748d1080d300a45a08c8b1182047c238881b136605145d583f1180e166c48f84090fb21f3452389ed079a000c58e8229106e021a02fc85b161a18ec6f0401f805200bc0a28b43103626cc125862d195a0754230804900f62d0411688331422307c4608c8b15922b3c26d8563021e052c41b898705d61ccc47585e509da301c44e8805091e0f343ec87850f6e17ec5fc8527171500765a38cad00d10066014802f0496051400c801d003e2c640138471023a2d0c316805f00d21114221843f1682322c5d583f1123e166c5a18029191601a440d823313661f641d787cd127e217c03a802900e6092c1b7803f01b2042c08483fc80eb2d8c58e40718c5a01a42228009168101a65a38b0d00a5017e316840900522844017824b028a2c64238811d00be0894034807d07e20fbc0298bab09fe2cfa034c22500fa221c029405f814601a418683d1043e2d02029c117168d0126017824b168e00dc61d85e900bd00de5a3806d062e028c14b81d903ce10d2014c053168600b459e83ef168e235c31d89d715ca159c58680ad152223fc4f8881b005205141db4029967a00b45a38d0b001607cc0298b43005a087c5a08075042a173c59d8133040206645a38ae511ae275c586875b0c5a0d9c1f7803d051217640eb807111c6089401b8029001607cc4db8b43167e2cf4253874f0a4e175c17b860b168200b40244075968600b42e78b3b043e2d04005820103322d1c57288d713ae2c343ad862d00ea2af402983670dce1b942ab836503e60fbc0ad80b5109a206401e82890bb636d45d885d902a5056e5a1802d04022d1c31d84a482a71ec40eb87d10afe01ec6e0414b967e00fc043809704960fbc0a2816b02fe2c640cb89a1168d050e1e687bb045504e65a0839b0445048e04482a6822f235c3b140c996821114038825909ce0caa02ac0551682179449b83cd09e214cc18189e913ce177a03ec14302a6004400a8143168e17a459e865b14ee2f845858b05000203241f78b4311ce04e4200814b032e077c5a088c11366206c4c5815b051601f41338d2715e211640fd81230bbe2ddc49b81170c261864115822719f6134456982ae82b70b8c00b8011002a30f20a9c02d168d052e0088015168e17a432d8b43027210041d68b3a82732d1c18a89b3002200545a385e916b20fbc4738b43007e196c53b800104ce2bc411188c10272004400a8b470bd2196c53b826715e226cc460814b002200545a385e90cb629dc1f788e716b2099c5788b43000205f422b8b3b096a1efc6068a7a8297313449d87ca8273048c1b782c90252115c22c881b16ee325c7294129918226cc59d87bf03f2303453d89c709a204a434c8531125504a63df8529092e1a52091caf1168e24ec4e6892a8193050c5a38011002a17a459e865b14ee005c0008b3f02962d044c388c103022d0c008801502862d1c2f48b3d0cb635bc0a58b41167e261c53b8b0b160a200c09c819702ea048c57887d50c5a37945318639055603241e641238286004400a8b470bd22cf45828b0b0cb629dc59f814b1ade04e40cb81750c722cf40ad812916822cfc40184011182261c5f0877b0eda054c0c38613024606f453180c8830f2d0459f8401118200040a986130c32089c56983cd0456204c24241299682230453b81bf167e200c4c38a6305561974064812912d231420c0c9b3106e0f441338af11686200c431817d05be115c5028b3b0f7e280c066861103f230340aa8b810c6505f60088015168e17a400b83d1106e230432d8a77103605e61338af116ee184c6a04175968e1ed418a8b41100603544608d271bca109c1a08a591482227c11c415b9682230449d85f482a729dc5bb869d10262a8209ccb41167e10044c38a7700022cec6fc8aef0f7e187447c8139035625ac606414b802200540a18b470bd22cf432d8017000220c46348b4315e206645d1814b1ade05d40ad414b8002050c0088015168e17a459e865b167e2bc40bc8b3b14ee2cf45858b0507e2296442b88e70f7e29f40df815b189a26cc291872f14961d240a582b1033e054c4ae8a8a82f32cec1888a77002e1efc1d682df077e16d4145817916761efc59f883713662c2c582852314961cbc4ae87ac82f3313453d8b8102d105d66fc88f882b729dc59d87bf14fa10040dc84a31bf2187460d8523163d053e5148a8f079d050e5868b3c827729dc1ed41379676235c29584628233033c113411594ee382a089ca7509b21f0c4cd8d54820f0c64460835481fb2d0c0d0830316c903ee5a1885f0342060432440f58d460eea079c7d9074a29d469040ef8a820672075c85f154208ac309863481cf034c30c861316b60f342f2850b044e2f043378c0081c7261c60840c98d4e03ac1dd40c3967e2d0c5318bab019e181407e40c194ee13b205ec937079a246448d864d06c102c63ec8784815b)))) (q (q (q (ReplayFast.packedGroup 6 0xc2c6578b01088a01dc12c801f167614a40198c3b044a066401c8001070900ce0a6803301c22b8a03ac52b004501c60398b4300d200a402f8b47013a01ac011852d00320a5c03887d9074a0ebc1d885e904b62b8c26d8a750c7201f453a84db159e2d1c4838af11a4226cc4e683a3103617d444788af00ea223203ece35167501d622380bc80e300a402f8b47004614b404e8297168601a43168d271a4a07bc1ec8b3b00e2017c5a38029034601cc04e80011b36096c57184db018211d2038c0710a5223e2038c01916761efc02f8b47005201cc5a18c8b00ea2cec05b80b300e22d0a03acbbb04c625944bd807d0072196c2cd8741045a29dc4cb823f0ad901ce0348b43005218b402f8b47013a008c296863d029a32ec14b88e30bd2000403e8d2507b22cec3688b7d0ad201c6432824680d32d0c02f8b4700d201f401480230a5a0274042829711c601c4035896512f601d46458073007217a44bc80c2810b00a4035805f168e01a44b2897b00ea322c04e8cbb061620842c78e6907ba23a4039c93115c501c601480230a5a01ac02f8b4700d225944bd807d00ea322c04e83ef06fa01c44898073049a29d440d80f302f232ec1ee4075991601e4125809d167e021c1f7836f007e0df407f82c9122617b411a8071059629d471d407387660a5c190407195f60312034c0291916017c5a3824b013a01ac0348557024101a659f808706de01bc0818105078a155c038802900be2d1c1c183a507660fe4034407181ae092c03883ad12c62cec03c81970bdd01c64d98bda80df00a459f8d11007e019202fc06f00be2d0a037cb0d0052008c5a0806f01ae0c2c021801f05162cec36d852916fa01c44158b4280e32cec36d8b0d16fa23fc05d838480df01cc5a1406b91ae01bc0cc8b4700d623045a087f5060101ae46d802900d6035c59d88c1003d01be014806b004604b446b8b4701ae236c46088d5003e23e459d87bf114901ae03587c312ea25dc36086eb17a101ae3e1897712ce236c014819911ae2d1c06b806b04621b5c59d801d11822d02035cbd100521f0c4ba897712ce191426982e50b12170200ec24b168e11144bc801d006e0ebc2e08c3b11c624fc7154065856e0362011c023168e235c5728ab480470064014802300ca18f40a68b9119762d0c035806f12ea25944b78b05161601f401c88e314022bbc0ca83ad074a219c3fa8c9107c618b45a08359172a04a2037c02300ca158c31e87bf0f420b92035c06500461efc58686db036501965a1802300ca0eb41f7819c80cb01940148a01013a008c3df8b3f00d60c2c22287a31602270c1d683a50876030457c8b9502d2313452588d90a0901ae59f8b41130e00a4645806500461efc1d68837074a024c2cd80ef0ee6163c1d689b31682261c46088810bca2b3c5ae83cd02aa184457685bc80d336e413340658052019401181990dae1b641d683a50fea2d044608069074a0fbc1ee4069967e261c077858f110218b45278b950415019601186db161a1efc2ab89048047008c500404b829a029c571402380522cec0cb804b15e2027401180291676065c0258af1046e00643d18afb00d601a45a08e4919760f442cd865b046205645a18a7714ba187c426862d144e089c0ae84f2804701bc0a680330132008c07680f700ca273c043406f80522bc4724806f15e200a40098ae504ce273c1a480dc80df0f44133875d161a1a12034c02915f639243d18b4104ce01a472a406b80522cec57d8e49013a065c1258b3f07de0dbc01f80c500d60b2407f811b073101ae5788cbb15ca099a025c04b11b62ad2025ca0100962cea00ec19704960dac4bc8445003a00dc2f4406980520dbc59f834b06d6208c58688c1168634ac5608507126e196c53b806905363134306869280d300a41a58b0d0a92324c4eb884d0dce129432d88f906061372025c02901ae007c4608ab4803f02741258b41003e0dac6204049814e012a00fcb4106d601aa00ec0a70066092c03b8e7480332d0c00c8b3b003a2d1c00f896f009201a401c897b12fe25944ba81450052160c03e8071168e2bbc017881b00de01dc657887b044901be5a08c8b00de17a4036887a80e3170c68085f70f82161426d80710b9600a42c28b47028a160c5778c8b010a39a4037861507be1f6453b8bcc80e32d040218071005e2d04657836b00ee092c01f885d027224fc73a407192f20a2c3be87d9180e29dc6e7406f968e05142c18aef16b225e4693859b09da256c53b881b0c2a2dda034c14507a223a40f58d4509da187c08a404980322cec0148c1f142620ca01cc07d1b35007e00f88d511b200646308b3a803f00745a38557003e0f9459f832507ca264459f401f80320eb459d401d9a16006459d86db15d2007468089b70f8204da00ecb3f07de00a41b7803f010e092c0a2809d01fe05fc0b58b43023e17b403b8d0900d100665a180190332065c1004019968605140398583003a006400f802f02e600a41b5807716860ccc125821f00be0c2c708844509d2012417e8033014e03640478b00803f00a4017824b06d6206c5a189b3028a0c2c720844500d6000c2ab801f0146029c2f4804916aa235c21c401f80720dac03b824b0202174c06c4019823e11c440d8019168626cc0a280291682322c02f80690c5a2b3c02480a71066284460f804b09b6) (ReplayFast.packedGroup 6 0x213440d89b3106e2d1c2058045032e2cec667861b0af623bc45a848b096e0ba42cc84f680472d0c4018a631036008c02581a1148e18143ec87608097298c20985af1b6501165a389791c821f646ba85f4807300a45a388c100862d04222807706d60cb4044828b167a00745a1884d11b222d44ba895f14c6206c4d988370a9601143ec83af076205bc49f8b01011600e442688d9116a1e843d340399676065c274818b1c82012c22a802f032e2d0403b844507062c843d082ed02e20a5c06481e70071012e109840b0526104c245829504660d141a1404585162d1c4608b41088a298c42b8d25057a2cec174861b17a100e612f80f880532d1c185803900a62d1c59e830b1682152c01c812110362c2c41b8cbd003a12444c38029001226cc46d8b4301aa00f459d819700460114578805d1686200c5f8804b17560f2c316885f086e1f64324405d80ba2d0c59e830b168200243ec88e90342217426d846880bb13b441d889d113e21542098c8f09ed01165a3801d0a962cf446d830b1682002401c81211686035440d8b0b160a20dc24889b3156a17d449a8cc70f2e116c022863f0c8219f2029cb43168220dc0e2404b8c0a192c6b4404598ae02fa01ec81b02422c2c58288371366333c577861b0af622d41138ab5126a12bc4fd81ad198d00e65a381eb168e00a459e830b168200244d98cbd103601145a38cbd167e2cf400e8b430b66206c7ab8f45070639e41858b41001226cc7648317062a37bc6b28ccf1676065c02587d909da337c203803307a2188c0978039007a2bc455b404b968e2cfc4d9830b168232f42a5804b168e0c2c5a087131d923b7c00e8d6504c200bc6d7809f0852333c5c38b3d001237bc6cf842b00763a3473c8cd9167600ac6e28b430b66206c7ab8f45167e26cc65e8317062a0d4446d8a7700a629dc59d819710362d0c1c1830b168232f44c7820917ea2bc402e852d088224ec1e6885f034204442cd8177105e23a2029ce1b1452060c7738d91151e32cc4e98243134e33d47248623185e1adc2b8859b08e224dc0d0851d0455012e2768c0711d20684028885d09b630bc29385c5126e1892022c045045a23a409d823c808b2d0c2d98f571e8a39e459f801d005e2d1c59e830b1682002474687131d923b7c65e88db1bde35941308daf013e089c43282310c360f4459d8dc5170e269c015841f13a600ec35b8cb3040a2a3c51481831dce364465281a1053e37da01ecb471676065c04187d480731c4c76f8261005e36bc04f8429170e367c215803b167600ac6e28e8d168e33d4293824303f6274c1c88cb3040a0c140a74033967e05ec42e4029968e0c2c5a0883f01a62d0a011ca491c8204c45a0401f84ba0e9400f8015050630ec0da8184803f0ce46cd813509f210ca00ecb3d003300745a18201003e00640148b3f06de00f404b8087003a01ac5a38b0d168608ec59d8199083a18b4029401f968600745a389d700462a4433e86450065006600e8b47161a006400f87c30ac600e4239842080731b94375401d803e006400e8563166100765a18023003200740958039046205641d8861f008a1b6c54c8b3b026628dc5138b771032089a022c04b0c5a00a406b8039195e2d04645811d003a0664125806b00be00a40258039076205640098023003a04ac00f806b0a5614845eb8b3b03ca099c1a4804501b9017e0ee898b00f1012e01c83b10052035c6578159023a00740cc824b00462e3c025843703b605b2025c07b168201ac014898b12b100e6011801d0256066400c801f0f86158c01480390146029c1a8893f0bd200043ae88f90a5614845eb8b3b0096007c011801d005200e405180a706a224fc2958b3b0a4204ac00c800111f217a43ae81990f86158c03584451682017c01484451682008c00e80390146029c5bc893f0a562cec095800111f217a40cc852d08321b942528bef09a6021c01e85d9146e0cea02fcab1146e03940e4861315c238f2025cc3b00fe2a942f08a37043500e600e8199007200640118521003a04ac42688f909b20862022c7c30ac618b4222876b11022d0447d858f06ca213447c8b2d02ba21942c58a5f16721f3201cc01f004614ac59d8bd70052035c12587c30ac601ac59f8d11010e0fbc1b7803f0706189c145803d0592011c17882f31682009c316843f13da01bc1e682350452043408485c116a2136c1c6804b1c1d009e2ec824b18aa009a00ec6390046149c01c8c91003e1f0c2b1826312f62c2c582896f12ca0cd42f8802907621f6406b806b004614844a88b39008a2fac00e8029032e01ac0118e41123a16442f2401d9762206448d805f032e0ec43ec824b0f86105c2118037003a30ec2f2822d0e0628aa02fc029032e01ac27285910bc901160148197003e008c29080190f86158c03580e51a4233041158619008a33ac4058af11c8224741168b410b260f4448340398032007c01487c30ac601ac011865b146e18e42f8826312ca25bc293852112a203940cb89791682322c01c8ae110ca0c0a01ccc51079a2bc46ab85928067149c54888ef0ade12dc2b0401f804614b4014809d00be2d1c06b824b003e017c034862d00e601c403a8029168e035c1258b3b032e00cc01480d71676065c18b83490496027457188391262021c06e842308fd00ce1e888e9032610da00fcb4106d6)) (q (ReplayFast.packedGroup 6 0x24008407f81560284052407380fe01ca059c143168102c631c8246815b041c6144099940e002a04bce410819024e724802c8087010c5a1409184aa2cf2047c7a300590046008802c811b0b54005408b8f4600b2044c7db0015021e138800a810b0544005407f80fe0c72041c3191505002e04b800a80ff11dc1f6401188ee004200bc477002d00de23b8036802b11dc00a407d88ee060a03ac477031501ce23b841080e311dc558406f88ee3672035c477086901a623b886680cb11dc194405f88ee25e202ec47706d9016e23b8d2480b311dc61d405388ee20c2024c47709d1011e23b8266807f11dc21b403188ee10d2013c477168d006e23b87d2803311dc202401180a62cec5a38b3d0036006400689cf010e025c4e0881b00ba0044018803f075e17a410680490836009a01fcb470036014c59d89cf1382206c02e8011028a0fbc1ee4031876204fa008c3ef06de00fc1648b3d0032003404b824b010e344453a84d9111e22a43188047002217a4018805e8023004405386ff0522016402d829880bf2cf43e183d30c7215944d5405d86de2cf400c805d1475014e5a38b3d00360064006805280bb0df46c1809080a72d1c39d851916820c644bc800f0bd1006e4e780971b5e3594130809f168e39e41b78def00363d1402980151e0e003451d835519ea029c12185e9002e0fa420f89791d923b7c389803b0dbe1cec59d8dc518be274c61982051451014e59e86390036270402988670fea10143168b4116761efc5a1881b143e17ac033886c80a72d1c4e08d6504c230d44e7809700363d145a183831b5e39e41b78def167a3d5c40d8a75075a2cec6e2802b13a632cc02987d9075e0ec4079820d150a1a0c2a3838b0726392401a805d088a39040c5807716ee2c8430c83e717a20b2464b8bf480bb3a345478b430b663b7c6b28261013e30d41f48d9f083e3d145a08ec908ca1c4c460803b03063b9c6c8805d1d45014e73c8e8d1bde35941308c35075a37144e98b3b005632cc54785b314ea206c7ab8edf013e0fa46cf841f1aee25e43e98b411d922bc438982d707122ddc01d8f071452184c46081831492157200dcf4516862d1c1858b410e26270476f8ec9062e0c646b289cf012e36bc73c81ed1d1a37bc59e85b300a6367c66c805f093e00ec0328015197a07ac7838f570dbe201c208831d07da126467e8c331452386c108898f0ef2006c65983ad1b8a274c4d385e90c720acc2cd84f080cb2d0402e8a750c7214e202fc9cf1cf23a345a38def012e36bc6b2831900a6367c66c8f4506162d043898edf1d9207b459e8ea30fc600ec70d8a29067e017c0328b47002a07ac7838f570625019631c8a750a71017e5a3830b16820c6440d8b4313820bfc6d984cf14ea223a02eca750c72206c5a182ff1aaa30c426c86550d0e200445387bd14422bac38a81c680a7098404f8519170d01462a2886b0d89012e2b28b3c808b148449d892a80733b7c3898d8e8067048c196403182b204fc30f86391861003e00780110fc100be726892c8053384c5d8402381ae002a00fcafb07a1004e6328c85044d0036016800d0026028c1e94017968e2d041108978802b2d1c014801716762d0c59e801d1366007c4608039002a2d1c0178029002e2cec5a1801f10b61c4c4608edf003a065c6b282611b5e027c5c38dc513663d5c0118b3f07061f641d783b1150a24fc019852d052e17a40b8822d006a0bb435b8527044e17fc0188ec9088a01dc272818b08aa1164590890111fa02344a1818c80671f6400b8023167a007c460802916762d0c59f881b1366152c24a81fb1276241c0228157006621740288c0709b60b0c2e685c4808b2d1c59d8e49140100e6133885703f611644e683f1126e18e42f384f0806300bc59e80091d1a39e40158def1b5e2cfc4d389d319662a3c6cf81ed15ea113c5a185b31e8a00cc1028c07145206842ae8182803f00bc5a38b3d0052005c59d819700462cfc1c1836f1682193c222807712f213940c5832d07621154542893f01162c84176815702e239243c8852d1401005e00a83ad168500560118b3f00522d1c59e83a50806099c4d9845716762d0c029853300ba00545a1801d167a18e406d8038802b2d1c0148b43074a099c22b8b3b15e2007459e86390a96230432f8031013a012c5a38029074a099c22b8b3b15e22cf4460803100462cfc1b7809d06be0e2c5a18015002e017c5a38b3d00520e94133845716762bc432f801d00462cfc00b8015118200c41b7809d06be0e2c0288b4308a6113431c83830a962e7c02285b510ae0fe415d828f16d6092407f80d90f42244425c854f003e03c44bd824480bf349c59f8b47074a099c22b8b3b15e223040188051008a16d4229844d074a0e0c42b83f905760a3c5b5824900c9012e19c822f052e14b43d08b950f4e03e44bd85ff009501765a082210fe9014e42e80511425012e2578226808b2d1c22b8b3b15e2230440e8c768087287c0d0403d8f42294a01cc0cd018e13c2011c83700522d1c59e854b1366206c5a1884d0072010c00489870046065c59d857b127200f2021c039168e2cf400e8b4314c620dc0148b4100860dac222807705160cb4025864f057a0afc42b88f50fb224fc0b78045032e069459d82d1043901167208045156a2284296839d0d2230ea025cb4314c6) (ReplayFast.packedGroup 6 0x11c40348023032e00b4018836b000e017c1eb807d00ee0c2c0248455088a01d41d883af127e01fc59080a9011626dc3ec8b43012e10ec00e854b0c7a2cf43e18933000a01040128059014600dc29687b104a218ac0b189750a6a19e40178bcc800b22f4531803c800700b4018802300d2065c02f89b70fb20c2c5a18097087611140028b3d0f4216ac2ec800310362e0c4ba802880632d044608007167a002400e863d0f862d0c4c580910f4225ec05f85e701ce2d0200fc0db0c0a03aa006c261013e30d433183e91b3e2bd401d86ab1aee026c70e8d5f00a228a40254007812a35dc01a803f075e0e941d887d9001a2d043898def167a00b404286391b5e09ac003801d041a2cfc4918045003e1bd467a89c30f8624cc68283cd07d2367c01888c3103227240194031801a2d043898ec91dbe37bc6bb803f010a36bc2ce83b1006a01a41d7802d000e00741068e77095209ac022801f19ea34141f48d9f15ea00ec37a89c30fb22cfc4918b3d0c721f0c49983cd185e2d0c5318c8b074a00c400e8b43045a02c406380a08063089405180310a5a18b43148118808b0ec41d7802d003a08344e78b3e800f00345a08069032e2d0c03c8def007e00345a080851b5e35dc1358d6504c230d41f48d9f0b3a2cf431c83a5075e0ec43ec8ec91dbe01a401680fd00de00fc3ec800d168203f459e8639006a01a40cb83b1005a0ebc49f8005045a01342ec80070c5a019c0228b431682200c53180e3019e0ee40314045967e0dbc2af80ad13860192003c069000a00fc1d8802d075e24fc02685d90fb200345a080fd010a2cf431c8035032e2d0c1d2806b04be2bc4003836f015a01143434007967e200c53180e3036e2eac32481e900ae03ec5678a41000e230446189ef0025001e5a083cd016617944e18141027a1bd400383e080df024c0518cf50a5a1f0c499809b079a01bc062407980222cfc4018a631301018e2c980790292030c1e6403580d2065c01f83b1005a0ebc49f8b430fb200345a08005167a020c474841b012a018c59f800b06de004401a804d0bb21f0c4e0825f0c7203f44998015079a20044098a4508d61afc64e82c880c700fc1d8841b084623a40418069032e00b41d7893f16860e943ec800d1682001459e809501e62d3c1d689cf009a176403180851681018e31c8b43083a097c0098a6300c60a9402b8d18807f01a401f81970022273c59f4073968616cc1bb807309323d14255403f89da16542cd83dd001a02340478b411d9229dc2048b431aee36bc2ce8b3d0f863b7c6f7802d0c7224cc15583cd016e00fc31c87c3055624cc6bb826b170e0fa430d8bd915de099405e8d04807f367c06280c91aca0fbc6458b3f01962bc4023803f010618b44f640cb88122cf431c8a770f860aac49983cd005a13d4065808313de004a065cb3d0c721f0c1558933085a0722064c261186a2cf431c87c3055624cc6f780bb0136186c5ec8aef017a0992062c71304fa1f7c01d80a0816f2d0459e86390f860aac49983cd168626dc1b288c10cc202dc543880115e22b7401f862d172e0b0c4c48983144228fa050cf4516861c4c78386df014230cc5148d5f1cf239dc61f81a9002502f62dd8cf4811f00340428b40811b065c034407d805a093c64f406f91821562034c01716821cec59d4005800a2d0a00fc02d003e27ba032c7c30029014e13a87c300a63194269804f01ea35ea029c275117d013e3e1808d146e039200ac933166900160278095167a019404a8a75103600b402789c1002e2d0400a8005167a345c02988c305fe3552032c0110332065c59d83ad0f7e18e4339405394ea27043e184d90e9e319472e8578809f005c1e08b40806739dc6f78d770b3a12a457a8f451d923c1c05d804f1abe3b7c05e4015805a00540168033000a2cf426c86390f8619843b7404b9dce01f200bcb45001b2cf40168017002a003459f883700962cf4006808b139e2cfa025c4d914ea044c408889b19b5005e185802d001e014c5788095002e065c05a401794ea2cf43a78b3b0c3a094c5c28001102e01940378336801b0c2c016800d0096025453a84450616005c1d68b42802f2cec0cb805b0022025c5a187d9011e36a4089400d9c3202d4006800f0dea06640cb85e9002e270c062404b888a0c2c21d8069167606643df863900961e840df404b805a386463c804b1379031e05d80851b5d031659d852b0f821b242648aef10c220644098af318ca326c0cd40c38196015c0b287b1165502ae0e98b9f03b9028e1e880ab0449013e6af804e80271f0c26c874f1382220c009406d82ce120c0748521082500c60cb806d01460c5c3c881d703ce00c2060c9c30d9102fe53a8c30817b1b7c5148c3301433d5c5a18f450b66028205dcb3b1b8a0faa019cb4100ee1114185836b006502de3308728814b1ec45ce40a1900e029204ac81b005a005459e80a10332065c5cf8b3b15de1cec5a0836b00ee0c2c4fc835d012a0cb45bf856518da2bcc22540a1968602840168015016a0f045a040b5805a0cbc05a40ab815600b205ac02d0616111400780588157028c14b40a5860e01ca050c0a5005a005459e836f001a02841aa80a70bd2005c00489ce814b00b400a8b3d167e0dbc00680a106aa029c2f48017001200440cb873b1675028659e830b01062d0428c8b3b032e))) (q (q (ReplayFast.packedGroup 5 0x146bb86ab17a6337459e800f01060c2c003863d0f8624cc0058daf07d2367c0348ec91682002476f802d00ba16ac00f800d0391002e5a0878b0112002a007c00300d200b400c800f065e17a4222805a80332d047648003000a35dc0008d6504c21aac5e9849b1bde337401689ef19ea38742248d9f167a3b7c03480851b5e065c01080190189002e0438865013100060018005000e18f459e802d1976051c0a689ef0f8600043ec83af0bd2372c106822f16822cfc53a874f1622072c6328e4a8003001c31e8003000a32ec51b8069032e011c5788b43029a051c0388b3d0f86000430c845113b613345e68549000e32ec0018b3d005a1f0c0c886f48003001c31e8003000a00b465d89ef0dea270c51b806900b618b400d8001032e02d45a0800b029a051c0388b3d004a02bc293834f1b5e000c002802d13de33d46828def167a1b6401140258006001459e802d000e32ec4f78a370c7a006c00086f5138601a402d862d032e02d45a0800b1b5e05340a3807119ea34146f7822717b2008e05d802280172d0c59e87c304ea319400586f90e0a0cd200dc007028e00b40018dcb168201a465d820d167a18f40028a37029a0eac00d8b3f11c608bc036874f1621002e5a1804f04ea002c401878b117e014c5d584d315c203446d988511086243a004c00300d2065c05a8b41010a2d0c6d7800300d2065c05a8b41000a001c31e8def167a00b400487d9143e276c4ec802500d2002450f8003000a35dc6d7859d032e02d47648b41000e018476f8def167a00b40418cbb07a2359411686ab04c221945e981271b3e007406240258dea27bc02389c319ea2bc43e18c651a0a008c05d861d04d23034060869f07721cd450e8a790911008e6f78daf000600146bb826b1a0a0fa46cf859d00d2065c05a8b411d923b7c59e80c5005900761308bd31bde2cf42a780ba801b35dc2ce8aef01760312004c0090f422cf2004c00300d2065c05a8b41000e0184238863d005a00241d2801900ba2d740388cbb014e09043178043167e03e46978487196e30fc2ba8124801300246d78007197616cc238863d1e8a34b40038cbb1aca3d5c0018069032e02d45a087131d92001476f863d1bde00b459f8e79187e33d400640098006001c6d78069032e02d40b08def000600146bb826b005a27bc67a8d0507d2367c2ce8ec916823b7c59e8d6501360312002c069167a00245a081970169000e003863d00d22cf4016801d0046065c018836b0616012422280770116017c03a8b4308aa0ec41d783d7127e01f403f8b210152000c012815702e2028c01b852d0f6211c44db80050c5619ec0b140258006) (ReplayFast.packedGroup 3 0x1c4c76f8def000235941308003000a35dc3558bd319ba2cf404180070c7a1f0c499800b1b5e0fa46cf8663001a00743ef803b1e0e3d1436f80b9005a124c1088a29186601cc01c85451cf239dc61f8012802b003c1858b410006001459e8083000e18f43e18019019a03444e08014801b000c0028b3d001e020c18580070c7a1f0c5a0800d019a03444e08014801b2cf4000800f01060c2c003863d000600143e18933001636bc7648b411aca09846bb86ab17a637bc016885f003218b420d800d0a7203d43028cc9003500366bb8cdd07d2367c76f81c90456003450f80668037134c04040199bde00046b282610006)) (q (ReplayFast.packedGroup 2 0x2d140008069032e004459f801716822d0c5318803130100065a1800f06162d0404180010012000c00280070c7a01a46f78b3d005a1f0c499800b1b5e00ac006855b002a106c0098cf10032371457785250db214040e4807b014a007c0554019968207d467a809d071e352c28580548027003c1858ec91682) (ReplayFast.packedGroup 0 0x4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480008080000000a000a000000004000010084004000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480008080000000a000a000000004000010084004000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480008080000000a000a000000004000010084004000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 74, 86, 91, 100, 122, 157, 159, 173, 175, 207, 215, 231, 234] 0x480008080000000a000a000000004000010084004000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
