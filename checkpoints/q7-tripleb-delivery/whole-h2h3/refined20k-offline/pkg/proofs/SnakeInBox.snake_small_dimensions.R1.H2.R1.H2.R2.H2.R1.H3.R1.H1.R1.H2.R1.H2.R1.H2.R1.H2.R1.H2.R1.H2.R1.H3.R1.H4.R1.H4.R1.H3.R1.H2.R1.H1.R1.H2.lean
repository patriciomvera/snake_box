import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63b47586b)) (.fork (leaf 0x19a2744888d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd65a5348)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x108e0a264)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e2744d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xee5d53a8)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11b806)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1398c2)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a224446889) (leaf 0x144858))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe2dbe24e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c578a7)) (.fork (leaf 0x15e2b45588b) (leaf 0x2b3))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x19222424809)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfcdf23e2)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc758730c)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13065927a)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2bc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10de14266)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x6704e)) (.fork (leaf 0x1422744a88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12d82a)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xc05792f0)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x128649276)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x13e2644b893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe75c738c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239c728e3)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x10616f) (leaf 0x118e2a26c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0xcf597242)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x19226444809) (leaf 0x136e6627e)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12581a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd219c32863)) (.fork (leaf 0x10f1a5) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ae0e41a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x85)) (.fork (leaf 0x17627c4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf25dd256)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xbc5712e0)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x124e42274)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x128820)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x115623444)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf825e)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xcb58f240)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x133e604be)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac738af)) (.fork (leaf 0x11018f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x110619430)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12e8ac)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xc3d802fe)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x108177) (leaf 0x12c651278)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeadce252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xb355f2bc)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x138840)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x105603262)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xba1342280d) (leaf 0xd2d9e33a)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140850)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2744680d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd85a9248)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x109e0c416)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10ea1b)) (.fork (leaf 0x1762744d88b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf05d9256)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb956b236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x122e3e272)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x340580a012223846010) (leaf 0x148689510))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe3dc024e)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762b45588b) (leaf 0x2bb))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x114621440)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c868))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf625e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120890)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x132e5e27c)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x134838)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf85e925a)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x11e88c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x12a64d276)) (leaf 0x1d6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1298a2)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x11ae2e26e)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1941a825)) (.fork (leaf 0x1422744c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0xd159b244)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19623445883) (leaf 0x137e6827e)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb035e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10ce12266)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5602c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x11d80a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x126645274)) (leaf 0x1141df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe65c5388)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1a233c668cb)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x11762726c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1308b0)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xcd593242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x13224444809) (leaf 0x134e624c2)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x16224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe0dba372)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722c454889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11161b434)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4d897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d84a)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb5563234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11ee36270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xba15426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x106e06262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x19a1742680d) (leaf 0xd4da2246)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x13a66d4d8)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x124898)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbe16c2784b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10960b414)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x148860))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12b826)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x121e3c272)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a228448889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe35bf24e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e27c4781f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12f8ae)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc8589310)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x13165b27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10e615266)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x79072)) (.fork (leaf 0x1422744681d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf75e725a)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xc157b2f4)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x12964b276)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe7dc838e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc758e3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x108a0f) (leaf 0x1378be)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda19416825)) (.fork (leaf 0x1822844e899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1035ff260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0x122894)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13766727e)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 4 7 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdb5af24a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xee1cc33863)) (.fork (leaf 0x15e2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1338b6)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x87)) (.fork (leaf 0x1422744d895) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12c8a8)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbd5732e4)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x125643484)) (leaf 0x3bc3f8700df1b43384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe5dc4250)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c678c7)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1368bc)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1005f93f0)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x121812)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 33 4 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de3ac678af)) (.fork (leaf 0x12223c46889) (leaf 0x145683286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe05b9370)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722a452889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a432)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12620c09803)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfb5ef25c)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x12d653278)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12a824)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4561234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x11de34270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xea1cc1a833)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x105e04406)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xda1742680d) (leaf 0x123896)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x139e6c280)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10e18d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd95ab248)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10a60d418)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf15db256)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba56d236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13a844)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c124e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1d62b45588b) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x114e22442)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xde13c1780f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f725e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xca58d240)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13365f4bc)) (leaf 0x1de39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23bc738af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x143856))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b736c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a453889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x640a813024043084)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf95eb25a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xc357f23c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x105177) (leaf 0x13c8c8)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe9dcc252)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x11be3026e)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844e891) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x131832)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd1d9c336)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x13866927e)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10d613266)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x5b036)) (.fork (leaf 0x13a26c4681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf55e3258)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xbf57723a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13b846)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe6dc638a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235c6a8d3)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x117e2826c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd260)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 15 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x114a27)) (.fork (leaf 0x14224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12789e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da394568a5)) (.fork (leaf 0x1d22e454889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x111e1c436)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1322240c809)) (.fork (leaf 0x1be2844f88f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfc5f13e0)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc6d8623e)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12f65727a)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb6565234)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11fe38270)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10760740c)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd5da4246)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x13ae6e4da)) (leaf 0x1da3ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x124818)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x10960b264)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4e89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb7d68236)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12163b272)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c4748d1)) (.fork (leaf 0x16228448889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe2dbe37a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x113e2026a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba1340e80d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12f82e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc7d8830e)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x130e5a27a)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x15e27c4780f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10de14426)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x6a054)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12d8aa)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xc0d7a2f2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x128e4a276)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1141f5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe7dc8250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x10716f) (leaf 0x13783e)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x7a0d416825)) (.fork (leaf 0x1822844f899) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x122814)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x136e664ca)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e2444788b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12589a)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc32863)) (.fork (leaf 0x1131a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x133836)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c828)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xbcd722e2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x125643274)) (leaf 0x1be35c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1288a0)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be35c678c7)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xea1541a815)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xffdf83ee)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xcbd9031e)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13466127c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x11318f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622a452889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x11620c05803)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfadee25c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x12ce52278)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11a804)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1388c0)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1622bc1882f)) (.fork (leaf 0x1c22844e821) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x105e04262)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x1408d0)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63ac7186b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd8daa248)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xba16c2a853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10a60d264)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf0dda256)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb9d6c236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x12363f272)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a62cc49883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe3dc037e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfedf63ea)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xc9d8c240)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c)) (leaf 0x1ce38c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1de33c5788f)) (.fork (leaf 0x15229c52889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf8dea25a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xc2d7e23c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13c848)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe95cb252)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11b62f26e)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x103e003fe)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xba1442680d) (leaf 0xd1d9c244)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x137e684ce)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10ce12422)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x5702e)) (.fork (leaf 0x1ba2744d88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf4de2258)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11d88a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x126e46274)) (leaf 0x2023846f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe6dc6250)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63ac6d8cb)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11762744c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4e891) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x101dfc260)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xcdd94242)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13f84e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1a224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12781e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d22c454889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x111e1c268)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x12222408809)) (.fork (leaf 0x17e2844f88f) (leaf 0x160eba572))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfbdf03de)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xc658523e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x13d8ca)) (leaf 0x1da3a472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722844c889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11f637270)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xda19426845)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x107607262)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd55a3246)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x13ae6e280)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15a2744680d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd7da8248)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x109e0c264)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b8a6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb8d6a236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x12263d272)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a22c448889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe35bf37c)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1d62b4558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x11462126a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xda1341680d)) (.fork (leaf 0x1be27c4781f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x120810)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12681c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2844e81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf7de825a)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x11e80c)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x129e4c276)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x129822)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x10a16f) (leaf 0x11a62d26e)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e899) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x13623445883) (leaf 0x1376674cc)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdbdb024a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d239434865)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10c611266)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x4f01e)) (.fork (leaf 0x1422744d88d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xbdd742e6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x125e44274)) (leaf 0x10d1df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x1458da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe65c5250)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c6b8c7)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x116e2626c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xba16c0e81b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x130830)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x121892)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x134e6227c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 5 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de39c678af)) (.fork (leaf 0x14224447889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22a452889) (leaf 0x15787e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11161b268)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x14620c11803)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b866))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x11f80e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12de54278)) (leaf 0x1da3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb4d62234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x11e635270)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20230440841)) (.fork (leaf 0x10e1a1) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x106605262)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd45a1246)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x13a66d280)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x10f18d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20238440861)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10ae0e264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x5)) (.fork (leaf 0x17627c4d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf1ddc256)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xbbd702de)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13a8c4)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2644a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c1380)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762bc558a3) (leaf 0x63e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11562326a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f73ec)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xcad8e240)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x133e6027c)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(finish h)⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x10d18f) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdfdb824c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a453889) (leaf 0x15687c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x110619268)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12e82c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x106a0b) (leaf 0x12be50278)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xea5cd252)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11c63126e)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xde1ac1782b)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1318b2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xd259d338)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1386694d0)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x10d613424)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x5d03a)) (.fork (leaf 0x17a2744d81d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf5de4258)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xbfd782ee)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13b8c6)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe75c7250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ba36c6a8d3)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x11862926c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xced96242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13666527e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023c4778b1)) (.fork (leaf 0x16224446889) (leaf 0x146685508))) (.fork (.fork (leaf 0x109151) (leaf 0xe25bd24e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762bc568ab) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13583a)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x15222414809)) (.fork (leaf 0x14227c4781f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfcdf225c)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc758723e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x12fe5827a)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb6d66234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x139842)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde19c27847)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1328b4)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd5da4346)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13b66f280)) (leaf 0x1f63b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc4584187830e095222fc8990aca25142b144518cee1b72227c2dd11fa0b7a225c6df12b21b72103c2071145111e238889c888b2264313854b0387226420288210ac906f60e181bd0465110e16c82e101020c2411b41c7839e071a0fbc73f03ee1d12220c525046910fe12f84ff0a8e13e221ec67b0e7d10ee3a389570e8904fe09f889a887317f421bc6f10dd6095221ac6a9105e1b72219c877113910b63a7842c88630a4c13c842f849a093c1194207840e1cb4216c75304a9071e0e382328857226c2c189410af9031606180c5046d10a638787130469081e4518729040e1cb2211c245048208ca124c24b049208ca207c227045a08da206cd3f1a9d0dae1b58b8a88170dac5c4440386d62e1a1f7c36b17090fb61b58b82855f0abc54f43eb855e2a721f4c2af15350f9e1578a9887cb0abc54b42f385e62a421f1c2f3151d0f861798a8c87bf0bcc54543dd85e62a2217ec2fd14e50f6e17e8a7087b30bf453743d785fa29b21eac2fd14d50f4e0058a6287a30cdc50643cf866e282a1e6c33714110f2619b8a0687730bbc4f543038606276a1dbc30313b10c1618289cc86b30c144e542b5937a0d6415a89ae876b0d644d543b38cfa1f4a1d4c28b04f10e6644d8583125616021c4c51d0b010dd62c385050ad502ee05d889686db2e7433f8b9e86d72dfc0008b80827704ec44d4119823215b2028c1fd00a208121a8c8990ad624842b4430793c6279403ec45f00fa228a17eca6704be29a2179ca85150e0b56294889c856729d44738a76855f2a4c1328a94855b123444f40b594a6294446f8a26816328ec0588a3c8017002c5268a3b147a0a8c005830f066e293405a89fd141a287c005833705de293405a8a4f146628d45138a1b14160dac4fd42a39422237450940b5947a28ec4f988d513e9002e1b680b5066e283c1878a01060e27c418189e1055e0ab415982d505e60a8c0058d4d1a9625c2005c00b12fd0a8e151898c85e70bcc4cb42d585aa2692159c2b313690ab615689c4855f0bf44e940b5866e0c3c1778303060a288c5128a11142628344fe89ff13e627d44f689db139a02d415a82af135a26bc4d4899d0202266a05ac9bd136e26e405a835086db0cdc18782ef146e28e45138369143e28344ff836b93d6278c46889e486d3289c50888d914250d661ac899904ae266a1acc2af13390d462608896866f280c1308a04861f0bbc18389ee85df0c3c19b82ef056a0abc4df89c1137226b44d789a9133a03fc4cd4337860a273a187c30313b90c1e183830505fa2742183c30313bd0c164e3800313910c0e4ea825d13ad0bf615682ef13850ab615982ad13650ace16a82b313450b5617982d513290bce17982fd1a9635244b742fd801625f2179c2a313150bbe15682b513610ab615982ad13410ace16a82b313250b5616a82ef1a92351c4b642ef801625ea16ac2a313110ad615682af133d0ab615982ad13210ace15982b51a8e35144b542b5801625e2159c2a3130d0abe156898f055e0acc6a18d4112cd0ace0058974855f0a8c4c142ad855a0abc6a28d4312d10abe0058976855b2614151c8931301002e44789728013002448f800a84eb002448e800a84e3002448d800a84df002448c800a84d70024487800a800f002447b800a800b0014460800684cb001445f800684c3001445e80068007001445d80068003000445c800284bf000445b800284bb000445a800284af0004459800284ab225444888ac846f224c44788aa846b224444a88a88467223c44988a6846322340054223908a002a110c8430015087e420800a843b20fc005421b8f3a002a10cc79b0015084e348800684171a3c00342098d1a001a103c68b000d07ee344800683f31a1c00341f78d0a001a0f6c683000d07ae340800683cf196c00141e58cae000a0f1c655000506ee326800a8373192400541b78a7a001a0dac53b000d06ce29c8006836314cc00341998a62001a0cbc52f000d064e2968006831314ac003418788fa001a0bfc47b000d05ee23c800682ef11dc003417388ea001a0b8c473000d05be223800682d3111400341418886001a09cc441000d04de21f8006826710f4003412f8876001a096c439000d04ae21b8006824710d4003411587da000a081c3e9000504061f3800281ff0f9400140fd800e0f8c00240fb800e0f8400240f9800e0f7c00240f7800e0f7400240df800e0f6c00240db800e0f6400240d980060f5c00040d780060f5400040d580060f4c00040cf80060f4400040b980060f3c00040ab80060f3400040a787920022051c3b50011024e1d9800881230db4004408f86d60022046c3690011022e1598008811306e40024087836a0012042c1970001020e0c98008810303fc002407981fa0012036c0db000101ae06c800080d3035c0004067811e0012032c08d0009018e045800480c30224002405f810a001202ec0830009016e040800480b301ac000405780ce000202ac05f0009014e02e800480a3016c002404380b20012020c057000900d602a8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x175e2eb889c800f001c327457f8afe226a2c0c581113515b62b6889884a7094c451465d80021972137c26f109109c6138887c8d270014349473584ea0f1a23fc26108fd1cbe39788a28e571cac451419b8002066a396c72d11451126001844884d709ac3cf473184be037212dc25b1145096612c88a28d630974037461984ae00aa082c26502090dbe137836e827b04f444d4125824a22622b2c11f1131046e08d88988ac7048444c44f984be13e20cac007032913562b1889889a715ac44c44d18aca2262265c84f114902de05b889686f70dec452444d89a2225a1ecc25d08990f3626a88968797132c44b430589a6225a151c619113d002600483ca81330f6404c8a5b016a29445298a5d09c228f45208a2b060a28441568a1281331ac41e68a3d14760a8c1e68a3b0d6202641828a2d142a0f243208307076e0d6438383b5134e23144d442a3944e28ac15183048133284404c8a128e5331042d28c42823b047444c47278142027c119471f8c461174258429985321dc413d470b9132159c25487098b4210b22c7cad70b1e2b62161c2c3046502f605e88968713226c2c383888c07226c21586030b160952383c70713750f361e68a44872b0e5468b46f3872a3452358c3cd148d0c1e18389e68c831ac44fb4055806e01540ff463f99e620cc67a422f97e208bc5f945eb965217ac59545f198821d5462145d5965217c4595408783fa021c0ff45958b2a055c12a8551800a08da2a6cb6503222d8a2a3cbf10de62fca261c5d5113912e613b88d7050110964618200809f013c2128896892b064431b86391136225c1aa804d02750fc607a889d0c6e226a1e9c27d120609da1e7c1a7073e0b621dcc7510e9a22c21b4c34f02160caa19bc5470a9a08d20c8c89f066e064431f889a866f190444b42a7854a0a9c44b830f88de132a17ec4c311490bce44d85270b7d098e131875511450bbe2ac855b04690ace15f832d05b10abe12b83f08163155c2a88234815f227428f85e50bb1002e1598709055e0bcc1818a8305fa0f3c1dc800b05de0c3c19b8a6314a229945088369015e284c529849513c902be4f589ff0162284c5088a5314a227cc4fa80af0972225a058ca0d13f6282c5108a33016229221dcc3b914360f4c05a8a2e879f0f4c05a83cf1466292c0058a648e13157455642b395822afc3848aaf05662ac2384c30314fe0f8c1f583db8aba2aaa181c3db0e120f345258303079e28d2384ca61079a291451d8a3d14be294c4708a50879b0c0c5188a2f06d20c1615a8a1686070ad41dc8a1c856b0f34384870b06060c1438382b48e170c1c4f447098d6227e2383c707112e26dc21289b88e0f26dc02789b88dcb2dc40038b728daf2eac0028bac8d9b2ee40e68bba8d831b0444b8c77055631e2360cc770f2631e21d0cce9067a33aa1cac3a11a260e5468843a18742229235fcd2f04ea34c21e8cd37001234e21e7c3b914420f44358830f13f90ee61e786bf060e0ee235fc6b113f51576550889f0aba2a8a358c9f3088e27d2357ca5114a613bc27482548d5b2fac5ff8c0117e22fcc5f2890917b51aae1fc84ac8d530954350c261046d1a761ff856c8d2314742bf468b80020714345468f84260952342c6f50d091a36414881710211a2e0cf819a8d13115c2e346878fee1f722c6c2950516163425846858df60952341c81d10211a0614986688cdb12041fc83f08cd71a5c40d88108cd31a9435482788cb7226c2be860302de09522ffc6010bfe118232cc7271145180e44d85bf032615f2300c6010c0610da32bc23b047208da02fc25d00b601c4037405b80b6017c0b3437f86fe229232ac8970926194e31e84ca8ca31ea43d582348acf159c44c44cf912e133c322808189b60952028c20500a20b8416c8089010208da326c6a30d4e08d2213c097112d013e213804f1135192e16982d1046519263c988968c8f228c39689510e5d191644b84cf02e2132a31ac7291145181e4108823034e07f2302c4eb09da22c22fec7e70fc61f843f2825509ca17ce27388b08bdb33243f48cca8bbf1d8c3b282548b8b059c467816a8b7f15e444d45a789e213cc458459d8b3a168c4584471913e189c23843a19a22344c1d08855114516963af875904a911c644f853f090618f4238459f873e094a2cdc7eb0fe222c22c8c7b10f5e08d22c6c4591145162656e8af28b0724a426a457b8cf615de3a489330e8502fe05f88968ad3227c29f86188abf1cc445144c78572131a29ec749126a1d1a09fc89b028623ac09f453b8fae25543ed45398a0213e229bc5230fa514d667e826f19fd14ce15f83828a63332466587f70ff20952060c0c1112d14be313889e8a5b095433287308a5709ec48582768a53150c4084513982a30a2288c543106a1a5c246450f990a09ac64344cd9a3a133227bc5df113913d615f837a88f311e469344cd88f23492264c7e30fc222c2263c3910705130e1c188f506f11306268892709a512f644c8627097912fe2f285de897b152c254c8990ace06c42b2447588ea2272250c5af09f1125e1cb837e88e721c4239448d92ca2042242c5890b1a22c223eccc9061a332a1d0cd110742344a23dc6e712561b9223ccd2104e2348a23bc90d04fd11a6234889688eb21b4239c5270ba911c64a6861888d3132c49b84cc8287050c44d44618dda)) (q (ReplayFast.packedGroup 6 0x2284467c42d0e89232e21b8255118b19c437348a1926a119c45048c3851e09e2460c4d1026e134a40fc817103e22c245fc83105e522f66608cd291770a9425c48b98cfa20bc373426384c608da45bc7070d8211e437983db099a0f4245ac5e704a922ce13e890504f122b65838b1c915722ac4a98419106a1b8a455c419106a1b820fbc45507b1061e44b846f0e8a07dc0c3844c915319c412a48a78bce119c2ed4895912e1e3c44a48a1885a09543388748912b225c237842107950fde1fb82ae9127227428d85e50bb906de0db81990bb914b64518207085a116c2964891885a0954332872e911f225c26c8465089922361cb837a91170cbc1b448898ef6101422e862d095921f64518255085a116c39746ff913a149c237887109851bf637f86fd116120f641e889c8b1b0a4c26c858c90f718842b448798136027411948678a3e1772431c899066a03b4431810f0239218e44c833501da067c42a811c90c30fec157454f8aa6153c11a4855821a08ca427c381106621361ff82748cb71b7437081ed0cb5212e2a48545046921261fe82ae908f038407a8730908b0384421c1070e6107fe0ff88fb040521060b9817f089920fe2a283bc897f227428f84be907b118c2f3883989ee250c2ed48338fca1f9c12a482d8392027436642c385820b0a414c0ed0676069c1e7891105ad20960ce819a805f00bc04e81090c31131e26388a4904722941cb815b06fd2056451839700ea094a402c8a5072605641bd46e580661b92166c2cf059a08ca08dc899067603b408d88ed023905160a28149046d1f4603d82528dcb069c19d81fc8daf22640c080e102391b3601881130c311afe24783d88d5307640ed823283cf19dc32e41e383c6079c3e943ef993231b41f7469d988e316a348cc1d18611a1e5fb8c0c86db0db45f0466d97962f82324cbcb17cd0ede1db86cc8a9b15343664641965e2d0a2cacb2f16910f561ea8b188b272c0c58c455d96062c7a1d7c3af15e506f60de8ace8a6b2ad456744a1837a2b221f6cab515910f961ef86e517f10f7e1b686d717c50db61b683b707be0fb45ca436d86da2f321dbc3e5076e1afc5ad43e587c61a745a243e387ba1a4459843dd87aa1a1c58d43d587aa19b458243d5875e192457a43af8476157456f423b837a0f9456541bd87420f5455b402b801e003412b8047037a00aa11cc23b0df21c0411c86a886cb164c0aa85948563153c3d3825f0a46140c250423f856208fa1b1c36506c50eb61d783ac856b0ad41f14359856a29041ac864114b10e8615a83dd0a6a290a1cac3a107291cde1d087368e0f1c1c39b47c9998e33623e1ccc519b11f066638cd68f7f331466b47bd994232d23cfcca119651e76631840a8f3730fc62a4799987a31523cbcc3f18a51e5661e8c528f273054615478397da300a3bacbef18051dc65f68c048edb2fbc602476787d22f5a1b5cb4f06d51d965a8836a8ec72c9459d4761964e2cf23aecafb161d1d5657e8b108017002c57543eb80162ba21f1ca4107b90ad61f182b514310f8e50a8a2c87a334a41e843db9a5234b204cc09915a50ed604c8ad0801702640058ad486070ed455c40998eaa0f6c1f583e301320c0c5404755876a2af23a3c3b515750f4669583d088f3347c23c43959a1e0e5239bcd0d07291bce68486f28743339c1d0470799ca0e82302cce30c091b066708604881731d4205440398e6100a287cc710a1e1b0463f450f8a1e3232372cbdf0daf0db45e443e997360fa21f3cb9907cd0f865cb83e08d9b2e4c1ef436d87da1b3436b8b9106da2e8236bc6d7175d1b363668bbc86d72d841b543d796be0f5a1e4cb5d079115365ac83b687db1afc1f686e516ae15345b346e58dca2dd235fcb410d3b2cb4348cb170d0f2c04336caf10c932b6c2aecac707cb0f5455943dd94ae0d621eac6410aba0f941ee8a7914aa0f522aec55d1549190651f8535942a28a2183c9a9060d10364d3830687a310341e886bf1a690f461e88d3c881b103429a86bf1a6514d61e88d3a874314d467d83a119e114d629a8d048c0b181467c83a119dd181629a8d028817102c3608c828817143c648440388061b0464044038a1e323a1f7c3ef0d8231f21f7c50f19150fa61f483ef06da2ea21f7c6d7176d0fa63668bc487cf0f9c1f4836d174d0fa636b8bb487cf1b345e143e187c20f9c1b68ba487cf1b5c5d943e18d9a2f021efc3df07c20db45d143e18dae2ec21efc6cd177d0dae1b583df0a9a2dba1efc6e516f90f5e20583d70a9a2db21ebc6e516f50f2620183c90a9a2daa1e4c6e516f10ede1f783b70a9a2da21dbc6e516ed0ed61da83e9013229f41f043b58aba2aa21acc35907ce0f7c1eb8a7a86b3157455343078792190418383b706b20ed438345fd8ce61a1a2bcc89b0b0e1a4215ec5cb0b921f4a037c25d00e601ba155c2bd0556192215ec76704f9037612f82bd01c603722b5c2930b1914e644c858b0d39143644c881d0a1a15aa299c8a5072214ca1e3c2570cd90ef612f853887031f843f186050bf90dd63c487910f1e109c13f4049808a226c02488350af10cc61ba889884eb12bc49684b482430a4413a8331077a0f1a08fc899023e238c090437d914a0e04486837c8afb15f444d464f870222921bcc37911490e0e1c188a48bbb177444e45d98bb222722edc5db1139) (q (ReplayFast.packedGroup 6 0x276e452864b06f51e8e452871110d61e8a165c2cb0efd100e630840293b310842df49d78f661eb41bd49d5846a02c429085ab1395274e166877e93a3101420381fc939f1c4445249cd91320fe449649cb8a0613e2240c41b090127260fc8254938f033c387867b121108a611482048cb7226c4aa86770cb515fe2c5857e938b19d4471825492db02fc11a48c9858a0b1c11943f387e60aba141c2a5050502fe06a80b90b5625b205ec897017a232405f49c3881a1e7a4e0c23b075e16240a68ac2819b03342f888a2932f312c287c99718be143a2cecad70b3a2b624dfc407040124862588921096523562c588d48e132b5c56c85990e1126f62db85b50469099e0da8254819b31041338c4280cf294c52880cd09c2225a030c06100cd26ee31c889692131944331865c8d3b2fc44848bf287df1a741f7406780ce059a462c4210dc110d63c488c4876719f421a416b905e0eca031c16500c605aa4dcc89d162617ac58e8b3292fb2264202897c936f334c36049b5834605124d9c89b0b0e146c2c04719913a25a40cb818688e711cc44e45fb8e2e1c6411a449587e212522eacb29165617542fd88b093632ce45898b1c8983130444b4541883e15044d7c3f9055d26b649b890b04a9049e2a083c6810f03840934003862a08dc3fb800280ab021c02a82369357265465749a988b209524b5c96b08f5269e3c4873e884b0cb40e0840f084a01424d2c639098525063ee89410fad268e311845d0959000e0018254934319ec32e499f831a050a4cec18102c925d607282d880bb02ec02e80b682af2f6c5fd8bfd0a8e2f1c336415595ae2b640aa8157046d020626c80808acb069c19681fc80f3047403c8564929b031c06488ae925b2264285881d09a113d6452839109e9058e033806102c5208e452892d05a6208c325492d914a0e5c327838302b20922411c249104524ae21188c2909312442a4841d10911e0613282548ef31de43c088b0916f228c496872a8c7f18fc4a6479d89060a8a181c92b158a226c44c8ab1029a0c0c5668ae08e8f18fc45b440d92ea1e721f7c40d12ea0fba287c9750a1d1536495874687c723ac2a643e191d60f82183c92b060e0f8c5a443e791d60f9a3b3c8eb0ecd0ed649583b4933724ac18141bd860e24ac0de4099925602621efc92b11d60c1c1ef43b7860e23ac49583b686db0c1c49588eb06d90f56495830707a90f76495830707b90f96183892b11d60f9460644a1860e24ac2504999860e24ac1f18b42875f24ac18383ae847724ac183823a874324ac18383a0816b24ac18380b48ebb002c3ae475580161d52383c63f0e0d0e5631f83948e6f18fc39b46058c7e1812360c63f0d811ef620687bc8f3f10343cf440392ea100a205c97518ca102a4cbc40d193926562068c9e8aaf121c2448234890312042ab88609327225c07b8415099d24f644c853907fe162c49e499184aa20cc33987d883c716d42db889b0c6e149c0f182350a9e0454179498f8cf224024c6c34b01ea04ea3d1c8510f45262e44c856d127b24f42b348ef827a23bc0a1411b913200e40c0811a93132fc411c8bf2930f2ca40bc8b2a930b07140e582329307119c3a14981913a21b429385dc89c3294c2708a5092ff22641fc897d8c5a1342115c307125608ec2c483af0b1e2b12114c229045622ba4bdc0ed00720cec09349498bae252426142238d2a1a6411a421d843a088c3ed49798b6a227a4b9c3c3114a221444f43eb8d2e2042005c92b07d625e4561897712e6002a4bcc3b5001525de0a68aae881b324c3d98c94860f25dc1838407081925de44c840d007a0c1a4bacc69053a319a4b9c3030131224644888a292e30d24195496f8b1e2ac2105c0ed023907e60fc87da83db082c0f68740917f22fc44d496d846a1644292843e914f229c44e487790de21dc1c1496b841607b43a44101820203fc1e54969889a04ac1e548e7914a21bc473496789ba137c458492d925a157a4b2c89704aa105c267465b913620d421080b10cb500fe44b84d908c61132016c02d007e18624adc34b0655241640d890492b319f43ef41a183421dfa4aac83508421b723bfc1ad03350a7614e877f114504e60b48139095511a644b846f08d107e60fc87d292a3226c2c3851b07311e8e3d184ca91ab161c12a41778e7e23543a4817704a9253e237873e929b330c3e488b7128b334c66a847d196e32f249cc65f0cb9054e56b815315b124de59485f516550e6e5708ae306b3163c56283ec856b0e6c39a40b5856a02d41ac4221844222c2271c4e308c124c65e78be48b332b5c2cc8ad8829b2b5c0a68ad891571bc4455492b94ee03bc53a4923913614743ed81b50b01247e44c85050b32134a48eccab197917e62fc8254920b208419e89051131238e471889a92370f6c1e848e191360bcc29388e092332bfc58349119136227428d8581036613da487c89b113a146c2ee81b30b01242e59485f91655177e62085df1885241607682de832f176c0cb84c29203198432e48ff83ae074411948fd8dc2254c37148f9882e1b82288c8210a2123de60c8c2091d72e340d48b8e91cf259426548e38a4e20c417988e1825a160246ec5e311b9219e44e85e510cd237e27c823491bb17a445848d99872313a025c2a5112d00be025802e835f06bc0cd48d58ce21d2410586e691a3) (ReplayFast.packedGroup 6 0x26664a08a5513310ebe4a08a55075d08ee4a0823a816b250405a458994aa16223aeca550eb9002e52a800b15f62c4223cc75508f113363aa84cc94ff091c6084a7d94aa2be253dca5515ed29161238c1288131024522820488131dec20484ac85c703b41c982e294cb188c38f8a6504e9245e40782a2809322940248251063a0c6418f889d122d29e63c78417119529de2c885250fa5245e452882f01da0e4c52f82fd05c60b9448b8a7094eb04e436f42418f1e107436e40498482012444e4a7384be10ba0fdc139085a09540fd872e94df0b8417283828093229418e831906460c7c41780ed0726297c171891714de29c4172804905fa193c0c2862702b229cc08e4049914a0c741908323063e0d2c172889b05fa193c2aa863702b210bc151879d00660ab42ab889700921862539c033085d29c643887a10cfa1f72024c521009129be45285bb137a0dec1be8257049e0934172843304661cc43d082d502d510e62ff843908c129b643989fa94d7120c04084b694d3225c152827691b709e446d8280948b0a745224a678a3a1f9c4ab422993aa08a245ac5e51169299601e829d03f9298e43889e6805700cc050802a94c300cc28a42418d46033c452831d063219dc1208a5f81da0e4c16c4a5d8f1e255252dc72704ed296644b84830f1e223c4b240a385b2028c16e43e5914a0e141c1809305c10f7e52a824712820f7c34389b107c9104659a8aff0b250fde20883f68b2b16541e44a57913200e444c80e3067604724d8cbdb0d391d5668c88731a35091e6038247180e1c5460442479146091c604452b94aa2be43aa4179964626c2025c2ad0906012c295417582f205d411b4a5595da16ec5774a4f914a0e44121837a8b77227c2dd889c89eb22941e0824309e928de4528a3706f123a617088e905b929361498a40949726ac6604a49904214a242ac1a70565043e08788548c8319041f14a47834e291a01ec407007a2262523c39105c1291601e84ac920f09fc483827c94870a9404b827a94830a9404b827e9427193447e436f86de22ba508c941112e28ec270823a87430e844a0ca11055a284a0f5c1eb0412250251fc62f17d128e6147809704f91a7e34d869f046928de489837e946b16bc2d8823492bf228c32c895f0e550e861d080b509c228f2519c55909f1255e3ec89570fb51bfe0888113085d0a7e14f828904f5014e087810d085d010e44e86430dfd01060218053040100d602080350401275614389d48caf2fc432b8bf294630f245998b468f032fc43c08bf293ef0844107820091d7149c3ef43d781c60b62032c25300ca096a1e4c8eb07910dae475876116460dac59b876716961e0c1eb85130c5e1e545f489c317fe1efc60989f70e8d0f8e47583e2945f23ac1eb476591d61d92516c8eb06d50f7e47583de86db23ac1b643e591d60f92515c39105720b82514c2c3065a0caa3e4ccb707d2330431f87c919561d1c65185ed19a519a6121828b0cd1145605080450c310e3628a84f9036216121c3c387071a27f2265c8a510a61c442654a258f56272a48cc0eb06160b7a2bfcb37136217ac48c4419913610642bf4a2390e211b44fd4911913a244449a890e94432b5c2d08ad8943f19c43a7853c8e032fc43808bf284cf230413384d2912b22543218896871f0e3c39a49618fa625843ea4a1d85ce32da50dc6430a4e1782501ccc919961fe450149258ada24942694a1981de0b62314c0f701f6224230ec61d0c5222c250bc4190b1615f250ac9b311a126a64d488a2941f001412a4a0d80ee02b2505c42d13c2119c21d43cb88d60f2a4d4c9a9040d234e20d88d293c7228c3a789e2941318dc44f4a078a4a13e2212c2b301d61092502c885113d139627284eb0a6123ae5aa818516a50266475809911e62b3204cc09915c923ce56b8ad9158a23cc5614a039992000c665486189122182500c3c11187090c46141678c6e227a092c14104a9020e0b2808302cd00ee44c803b0302049238cc46f0e3124b644c8621125927fe2478491046927f60a58147115d0f6622983d893f71cfc4ae874093f31e443c482808edf1dbc0e6827893ef30946698c391982313c20189aa93eb2ac429a889915c22b8c0a68ac307d926560df899493e7226c05885be93e3226c21088d293df18e4241844c93bf22641ff89de93db22642c3850709a527ae3c589e98f2209ea4f3c52710621f4a4f2c03d055d278e33388b693c310b412a86750e91277e096898a878f033c1e349dd8c9a15024eac291115d2656145828091a7226c32182f288d3225c3c78468878f0cdc1e347bd965205d4595425991460964469825a8ec31d845898b2082f712bc0bd84ac8f3f0f0c452440d881a1ef2205c40b0f790f86205879e87930f241f043b5876a2b92475c09915cd1ef64ca87bc87d3265465843e787ce23ac1f48bd893a70f9c5ea462f87ce2f4a08cc407023106160c2862f1131271e32889d4921300544e9424181ae24220d0c1d1048206824c9c0d7138d1f46451839f0fa11e7644f863d0f39263e06f899292f706044bd46958d2a263a4c6c111131921ee43d889e908f16c422a86be8d9b041c42342cb839e1b320e9c1d30595120634f8480817f036405f41278836049a3c0c6f90cae1c043c04003862e000a477c8ef11350e6e1cd85358a9a14d24a4c9491139)))) (q (q (ReplayFast.packedGroup 6 0xc415683b1113e122c2418897009222642a583230a5e0c7418c888d0c9e029c219839d068208fc11c893d113a23440ca8082873b0ec418f8031113e0c7404483a30c9e10cc24384890b2205ac293889c83d7144c1ce40359132134401a84070a29022618f80310762229444f80491132152c297831d063220bc04485bb11ea227431b880d1002202c55684ab069626cc2668a6f05b2090c07784d1093612641034089863e00c41d8889f090e012444c854b091214bc18e8319111a022411f881d0ca208e449e8929101a126c2428aa081130c7c18e83b10062227c4468321114a121c02488990a9612242978319105e164404481eb006212242438591009222642a5852f105e2074207880d0936264c212845e83d70e4c32782d9086603bc2228539085a22dc0f589a904aa0a741308050899b2a84290883e89572274044847310e21afc50544858a02117a212c5010aad103e49e898e87cb0504255439d985a17c42664121873a04821ecc64d0cb90ec6442889e86cf221444f4363912e1e3c237844c86b70394398434797e21bf45f9423d8cde24e2044c08911d208e644c8543103a27b2018c031110a227a106c44713f5070e3c8878b097100c602488990062189c44f41958f222a5a0b3c7f70fa9054633986f90dbd034e05589dc815319d42bb408b8bfa0952018cab3114a012444c831d06320c84191831f105e00c42dd88f502b2056c48b880b113a227c0c886390c7618c42a58637112e226c400895b069a022c43f8a7110e213241c0877714cd022e16c82e101de057c0ae81c309a20d444e884070522080428a842f04660bf41f2808b033621d40a8867f0bfa06543ee826701a615aa018c31f063a2294018825107260dea018c89d047221c418f831d111a2294024889906320c84191882f0152227411c8871063e0c7444688a50092226418c8321064620bc1a78a550cfa225c44f854b04d20be4283839306f60b64170824f049a03bc072823304ae14542c88407023200c454785fd04ea147c09240a99136150c293820d0a4e22642a18871103a27b449e823d141611642338791156e0a743bd8a9713a207f40b380a9154e09d2106c3930c9e0dec16c82e1014e093c12680ef01ca03ac0478093046614e40e183ab006a0ec43fe836303f202241ad825504c21164028829d04190be63a9898284730c7c18e88a5047209441c9837a847301241a5889b1132150c18f8319063a08fc49e881d13da10b444e8895068e0d04559888d114a0c841918083053a274426880ef0a020be41d188b70cc6227c134823885f3193c21982f911a21cc44fc42698b6e0f6211fc8a507262a0c32740839132150c452881d13da24f4216864700fa117422c8255143e278c3c887850f1a0e8c42b885b0c9e0dec1d282f9049a09a43988083047d09a6242850c847f1c9c4ea827a8473193411c423d9132150c40e89ed127a1e8412a8675155508e62a08234841b0e4c16c80eb084a103c4df84ac811314743fc8956806b023c44d889909a20d444e884070b0e0a1c13482010c320224106803506b608e41b3823f04792ade44c8543103a24f455b49f9853a1e443c789f9152e225c050842e957305bc09688fc8a0f19f444c881d0f42141c55589df07fe23042b3850102de284a555c2551066278c55587dc956f1e84323842d0a0f22643f3850712ae064c1a84ab5910e227a559c887113d2ab644c858b07fe159a555c4330746193a554c41304a925964a18964954f05fc2eb496f958625bc44d4133826612c2552c2a1050e09ea550c4891542155a551c7a10912121c4388a8f0cfa149453b864d154310a439e4a9f853a1dcc13c4a9d8cfa298a0f3c64d03cd0f6623683d892df12844b74a698906122c5344a99891216d42148a9895371c344684a998b6a16dc32689bd0ca21cf254bc29d0ee609ea0f3c6630f52079a39ec66303cd1afe39e89e6899b1e5426689c30f7d114e229846b0d7d2a56442889e95270564070496f8b1225bc1b54a678fc21f9c33e84c907721e1413589fb08ce1a124b2c0f701f614ea356c03f12c913365ed8bd10d5a2f945228157184a133233cc0df01f214ea32ec6630cf219724c7ca671253278c4d443cd81f603e404083cd125200fa0bacb2902ea2caa499c081131e1054371c93307990fce326816902560fcc33c86e29523104c1f9c2ef07e608d229dc8330fba14ec339851f04a9133661c8a7f189e3084266465b8c9a196a070c0e10e612a3e438816a911b2294121888c951b098412a47c981da1f2232dc89b08421e3c322865a95170db43434a89825612aa543c7ef0fea22c253bca7704692a1637189290dcd2a0e17282e095031be412a40498092227a52ac67d1235088610d8220938322941c283a5070501065288067008208da4a0c5e70bca237437b825492371e3c379c46f10e227ea266cc350806312c4d5850f198232ac6698cbd0e6e333c23c86051236024637984cc811702444ea88af01160a02428c385071622ba024c88500911f261d1885105b11d563aa87c886d729544a089c0848f091c3aa836a8c7f1d5431f422b94aa250411547478eaa1d1a343c2470d0d0c1e4a08a55060d1e4e12387928a27091c28941bd928206f21dbca5512820eda1b6c94114aa0db21eac94114aa0f521eec94114aa0f72250c9410941) (ReplayFast.packedGroup 6 0xb5c20782c7058a19f44388a8f0a3e1f74148889712661c9c21f842f05f2056c02f8002852319f448d425d8786227c442882f1132083c19d80371226103c0768393058e0b5c047825d03962614217815b146e029c049835f06c20eb403f425d9132103c16382c50676299412e889d11320cec076839305ae19f44178871151e17f418c852507e60be412a407f88660eaa038c07f00e1097612e8453046624cc44b420f913e083c44f867d105e1a9c35182051139083e417851d1102227440c8813132619f44388a8f14e209a410286790a4a1f8c3da87b707022a4429d8733085a1164233847f0eee17bc458420590e2248a101c109020e08ca0bec99907c500de44f867d122622644178357068a084410782030522102401b889f11320844107820305160a5441783b7113900de44e833b01da0e4c43889f7006e0b5c3ee8033062e0c54189843f046e08140ad817d00c50ede33e8871151e29c413486790a4a0f64326881113260edc53b8a9108591026108845d0c460cec2044949837e0a4c526890d148524ce0848a608c5721c44ab87dd0a4a19ec2ab43b1837e0a9416382c50e4e09dc127842f02120ec230fc62b0c3e1322494c7ef1995248e1348a76922f2a7444e479b913a21c431b879a88ef0a5423b8a969227227c48988851149244e44c842511362a7444e48f59136155444e88710c6e149c45f8949083e11b42c84409841e10244fb48e59666165213fc24304fd17ce6648ccb0fea332c29884e50fde17ca399c42d106611643994667885a20cc3338254918f225c07b89328753090c1d4465f8cbe1cba183c30707911b7e2d486de917b1e142cd48b787262256464837a8a0f313c28340418cfa010201fc89708de21c401f844d12d220cc4ab87dd0a3e1b8e33a80808113248c04444cf912e020437184ce90bb06d43ea43cb8f7e0f2a423c69f023208d241ec5890ab9133661a8c4f0999206e3c883d29007090c4ca43b78f6a0eda3fec8710cf61ebc4f346678cea199c34947c5913a21c423786430f37149c4a44747860629ea39ac9f514f51cc6324856a8dfb2ff453f466f855a21e4151806b0cdd09fe145827e871728f405a40d194a60344528429785c2239416d418b86720e2c14b818b0e691b7e31186bf928e0a8a358c83d10ce0952350c5eb16291a766648ccb0a620c5c18a86a08d2b03f407b80fb13211a1e18a82e08cdf061452b466b87d2330232ec8c9149d0b2e2d582ca85bb0b7448982d68cb72324345464797e22fcc3808a80826704cc25646338ff2000a30ccab11132226c562814d0abd055e53f869d02ad180613282368b072d2c51743bb8d5a02042c1418387760a440c145a195c229ea2c3c2b914bd0d961b28ad88aef0cec171456b97f629fa2afc3ed0b1114be0ac815b046514764a388108a33206c3d08947102113362018c4b099914363cd8c4f1386141e20184068a03162458444fb8c66225a1ecc55907b20bba266c50f0ea912ae2c4859288c7221445243cd88c60f3224dc66d0f021a1a24ccbd117c912165fd8a7f184110e6470843888d705d400289ac871f2c241c74411800a1aba1c7cb1313722c74208422d986a265a114cb47079108062c48b09163901c603886b0806f00dc1168200840b06fc114418383060e3a101c205118e080a21fc39301da0cec46482d88873248c4e444258f661e84207c33b14bd101e3df89ab079722f43a343b78f6e157a1d8c2c711922614530439d862a0c5c11b439b8f42251c417866a86db226c31b8950869b285c44d42cb8a4a272a04ac045012a0b2a1a1c9ff046a107415743418f5e1a520c6c18d01750c8e27d851914650c7e30084388633147c3fc87d48613119421d423f872625d20fec85d10b222c20f5c235032b11ac423416786da08bc343415f912e226c32d84210f1e0f2a090c5090f89046633089a0811321c444d89c513cd020e14981fc8093199c3e240418c9a090201ac523087d00c633a8166805b0ec445280310092226418e8319063e227c2448487005a094421482fd006a0d2c172889b113a23a42918a990ca2140451940358762229418f8031113e0c74016825105fa10cc244870f090e20bc33e8a77113900b618f832100620ab41d888a5113e122c2418897090e012444c854b09120c8c297831d063220bc020889b12b60d0c1a685910cfa00b447a815902b622745518871151e29dc17c851f11d20b642fe87dd05aa000412a80ef02be0c4c11983ff02420114552856d115e16844cf402d8062227c244848706320c741908323063e010444d895b0b220ab41d88483112e0124417802d15462272016c34f06320c741908323063e256c33e834d1132152c452852f105e23a41c9864f06f60b64219824f049a03bc07580e50bfa05ac3ee8233088a066418a80350a2a00b44018119046e098455c825480830124557899b013214ac53e88990062227c2418a3d016a0e6c53d8b0d0ec20c7c19083b1114a122c62b854b0a5e341c18e8319105e163c59f8a2d01120e8c04185bb113a2c4c31b8b21101a2004405857f155a12ac5a58349069628bc5ed8ac313660f9c26683ed194623a453782d91232162423e8a1d0612090c077816102ba2c2460b844509a22bfc5948b1d178e010424e8b33131218bc5138b470f060edc1e481ea810702241d1831f0642)) (q (ReplayFast.packedGroup 6 0x1a4c44d42f3913618dc2a9841b05e5153e2a788de89ef24d427b45a794a6169c52846938a9e08d420f863705e519be11e82548cbb198c4d043d18b5222d42e342cb85960f42315c52708a518a64b286948c33227c2d486370545182627b89351125125e4dc82288203225c237878f02020d0a1fdc77b07f6268a23fc45b08ce11fa1bcc88d122a125a178c2fb05e20de22ffc985075117f648a837a8bb71ea40bf45b38c461e72295c0b507d9145e5ff828889fb000c44c82b909f90bde0ad82cd02b605644c28233085e0bda27ec33b05ce0b8a271c243097f0a2c46d44978486125a1edc89b0d46193436983da85ef066c17b82fc88f315ac320864888ef1eac2da84fd0a2e28ca234c8970842190c234445390e219f44b044339876313a212caff162605f2204c92f0e5d079e2ac81e705dd0fce2e485c684d3121c13443e7857215dc1c982e506f90f8e15c840e86cb0d9456b43db8a4227ca1e6c42f07a50f1e126877e87770954216847e876b16ec33743b1891202ac54843858ee611da1abc3cd112d0c8e3d885af06450d163b283e6868328b41f3433f8eca1d9a188ca2d0ecd0b2e23c83da857729143c9429f948a309a144ca45184909061da8a7c8133026453e4217969a28ba102cae314f507ee0fd88a283430eec44b41958cba22920c6c2ad14d1023e2ad808e83171b7c44f41838b66227a0bfc70f0e79034e05c80d28097122c025416581fa18a209ac9ef112d04c605583c681e3004448440c9856e042c197895a818f1e9c16540a3867e060a049c6bf113d022615d81a080ff1a644244063931a226a01bc5b50f4e149441f4003913e000c244882f113e00dc001889d10e219f41a0848714ed00ee2c88846800705fc417889f006e0ec403f889903020e6c076839302ca022433e8697113a028c438825711920a5c00183190f2222e43788a0a8007227c4a3889d105e00dc0bf807f0112221444389730146023c05c80ab0082225c04b825710e20ec41cd889901da02340c58393030219f434b82d9052e0cf428e800302b210bc13e83830512029c049818d13fa013c098803b055d000e18c839301da018c4eb82f9085e000c083835b05aa1f52047c89b083e18dc45f408d811a023c16e40a3868219f4102889c8113227c1d8817f110e227452a8949112d01fe33e80370d2e227c044887f110201fc3c888b90de21bbc064407f905e227c01b817f0112221c43f888112e601fc0518897110a229406280c6819322742d4889d10e214f450583b90c62219a063c885114a031c2128898818f227434b851d151e147c063889d151e147c34b851d067a21c433e8885114a0e6c44c88fd082603242fe80ed05b9032617c825480ff20bc44f8037068219f451a807f1139031e37886eb0d721ad443e40c5848628e2051c3410cfa1a5c3c78a850482065405186dd0de228d42c8832314f210b4232845b0bfe1d2c23f886509c5028e12081ea8113085c10a8211113e2214452803707360d0433e869702fe2264417889d10e216a403f82570ab6221c43f888112e612e40c58a5505f2093c21788971192038c04b829f0112031447a4089905e1474044833d06ae0d14051818c818b095c44c88a503160d141ab88cd0f66031444e85a910e20fdc2378639062e12fc2ed86b10f8e1f2c21683e2818b225c04b82a5070a10bc0838a93112e04d407880bb018e03244a6831101890e1644b82a5012e22940c588b3051206341c2829701260e0a0c6c897129a063445743e38cca1a4c382870311b90c464288311052d0f6644e85b708da18dc23943c98fe609c21dbc525062d05960ad807302c9022644d863710e202221d8c88511490b5e04b89bb0d7d05fe01b889f02fe121c2448591108e083c44e417f806e20bc44f889907360d0433e86970ef622744388269040a02e41fd8a9101da05fc2dc88a50726182c0bd8425011505fe1cd877b01da2274438867d0d2e05fc3d68425114905fe28e87dd0fa60b5c3bd889d10e20e6c33e86970a3a1f744428609067a06dc452817f07610b5e442833d033205ec1d888a4811714743ee87d3067a066404582d6876309541c985fd05ad0d7e5438cca82ff227422c8467096605fc2ed4317913a11bc4d2430387260dea01bc899006e1eb421288a4806f227c01b8885114900de01b811b122509760e58932806f2f1c5588917060629ec51383a10c3200dc44f8899122620bc44283c31a0e2cfc12e889d0a3a0cf44cd809914fa2c345848179169628bc317852b0ec21d943b38483112e221c62b8489090e0ab433e85f119b621c4547862b0a3e083c53b8aa11342328c20780ed07260ec416b8bdb071e0c5c5f48b4713121db41e48bff179e29145f2879317f629fc6138797138630b461c8c4f08061d542878c4b186a308460b82430e460f4c148c7910a790976243864d113a083e2928a8e806f00dc08d891283ef18e44b4407f90e229dc02fc46d03ed00de01b85bb1132083c44f8913105e183402f8037113e16a444e405f913a0cec1c980ed05ae103c16382c50cfa21c4547851f05221f742fe8a5903962614393842f00be0be400140379132083c19d8037113e20bc20780ed07260b1c16b808f04ba072c4c2842f02b622141e18a37014e024c1af8361075a01fa12ec25d041e2264489882f113a0a4619d839301da) (q (ReplayFast.packedGroup 6 0x9da02ec7910f1609f2023c89704661c9c023805c868719341a1438f8742153456685a1071d0a0e14782828e8b22941c982b906f505fe111817e8b2b097c2ab435f87ba16520becb1502f90a861af8cc8830b01cc385415585520a844fe415384661aa428a414f95ae2b640aa88990b1e226c0a9814e823b22640c280ed0239159614585648e771a5c41783388417082c44c47398cfa29b219cc67d0f1e1b7215ac339056916260ea804a860f0e842a68acd0b420fb42c4838f15fe2c4c183472f8f220a944474723821e0cd4195430b832e233a075c0eb06160b6a385c0ed13391c0620285668df30a7446d46cd878211d232ec677137900ee214803a8ae306442b84227885e0eaa0c3c78b030d063e28987948013063c00441ab8356089c112418792d2061a314c87904f1187e2cc8a2104a90f4622d83d08b0b18c41dc44d38b2e134a231c8d50b090f1e3d2865c85670acc44288a486c7214c29642b3910e0aca1a7c52f06050ace44282bf05661bfc0ea82f7069e0cb4195436190e20be2159c801101607542318897078e19f417b82a504ee028404f82ad0a9601341b182b3078e118c44b82f708ea07541528277055a236c14e889d0c3d0ace44582b3113a189c17b854b10e2201c53187d30a3e0d8415185bb116d0d8616a81910ba223bc3a1842d07fe1c2a159c89d0c4e201c1b083f909a203bc1c982b28c3f189c43f88071102140c53843c788c6225c17b81d506c60f1c40283aa88c7221415f8462815310b4054825488c7075417b834f065a0cac37f84628bbf22744de83168b1b16343c882808bb325fc11a414f829e08da2dcc599144227821b1c363110a2292204c52d085a10220f5c42903d50c4e089831286c707541e083628ae30b542b8813a89f313e441f80ef05bd0d8e1c982bf110a0d3c47d832b02260d8c0ad86ff06f514ee0ac86cc8a330d644bb85a08a07213c1c08459124112ce2eb85d912962272037c15b00dd11d60ea88ba88c70e4c15f84830c4e0f041bd889d0c7216ec04944538b760a8a1f9c84104a90f9e19a836886b314d42d0835904090c3e31c830e876f24a466443ab854a296a1b1c19f14520c4e088823285ef0f0c44288a485cb2f6c3c1877117e22fcc3808be90df218bc4d682e39666085a0d7c85f0a060fcc51241158fba250c3ec400380060f0c1d5408b913a21c41db400380060cec44c4003875620bc44f88990006227423a825101161c44386870f0e260b941aa87a110e20bdc0e6818d022a0a9412e83d3013e22dc464815905c606bc39342f7811600b400182e506aa20bc44f84750e1e1c4c44c85b9113a1464440887f0e4621c43d0870f0e260bbc4178361041e27dc1d8846313c906be3f481af0fb9045643887a1112e18e401f873914ee1f4c3ee811506250b9623a87111132000c44e83ab105e0b94353836107ce0bdc12e8a55112d0b96417889f08ea1c3c016871305de1c440458899000616e41d58251110221fc22982e50a3a204c1b18899000616e4417889f075611d4045871108a6120c44b825d05ee0f9a1b1c36304ba0bdc1f3436392ba227444b85df0c7211bc3c785b506c60d5c4b4896710d2065c454874085cb22643d982fd05ca15da229c87f11021c4c387889d06c2114c53885870e461e84438867d01720ec428f83811066118c23384590dba0eec3c285ef0991118e2318a710a7603fc1c0845904ea12cc3bb861e8a13037c28483d08b0f1e84314408b913222741d58475105e022c2c386a706c11c8e44e88710912155c30a861114ee149439d84c2811720bc44f83ab005a11d4128889d11321c8c2c3840f072603b43d982c7058a1c3c389836110e219f410782ef02020ec4045872708ce1cba39ec7270ba21cba399c79113f51cbe40d89fa87f712241fd47238e1a11d2356c4830315177e389870f0852040644b8639020116e608d8002899f20e444e447589fa0eaa231c4530a4a10a21d6c8970c721ab21d5c89f110a22921b0c70f0e2621c433e8a7686bb2ffc15d43138a3e1f9426741e38c8217ac212408d884a0f5404640a78a8e2f1a046c5eb0c81000e001889f0786118a001c00308ea16ec44d85df107622742938899005a227c2dc855508c60944046889b0bbe227429387a1151d023651b80ed072621d4053808d13ae078c3ed835d10220d8419e83ad05ba0c4c1d5470591a6226a23ac5df113620ec44e889f0c6e155423a88a50a4e238c44c870510e22444239846703f209543d9803107260a5a382c0030bbe227c44d883b113a18dc38244758f5a11d2382c89d0a4e21c4239873b12c107e644d889d0a4e238426181f90bb911d644e886d1136149c23a898111c207e60b981f88bbf177c1e1870486cb242c4c383648e0b177c15c80030bbe094444c871105fa0b942bb46f58dea2502381c29311b51bae2ab818a8bbf000c38888a4897f036c2ef40038006226419d84be800700b400146df8cee297225fc4bf05722294442889e897f12fc27e88a4897f13f444c87c9113a239c2dc889e8847108c25f43c783a20f1a35fc30d1455082e0c0820a83f31f6c0fc81b704a91ae63a289530e85179644e86370b521792350c095086113f601684fc8b2b165435083068d6b107c43046b181be231a34ac9370d5d0a0e04b82828c13274c5f445e5913a146c2f286088d27) (ReplayFast.packedGroup 6 0x2562373c461116220ac37349338dfe00b2497c6a3134114de0918a888813102407785368f4f226c0c882d50f4d09fe0df827e86570cbc087832a8ed71e443b588df8526072413d4765821a014c46f472391161d920bbc5e102ed014645181a7048601420f1c2c7047d05f60f1817c8a6f148c41885370fbe0ae43914929839210c22a8c0f901b6282a0c2c015001a14bc0c2406180ce03442a886ae80b7018402d80bc8e470c3416f44fd913620dc3494065857e226427e8065038e1c8a478c8f1113507de44b89ff03ed15ee387857a924719644af829d0501248624987d6923724ec15145e18bc21b7248bc40502f5055e0ab856a922b0b5407a8a8f11391f1e4dd889c863f220443f831e8e371c6c45246fd8c461174535466d8ad61bf44d8866c8dc30074510846a8537228c14d87c6833b228c0ce852e8b3f00542cf468382b614bc2cfc19f087d0e2e3d0868286b30e2c1ac4075914601d42cf46df83920f0419546b38d661aec370441985a603821a6c34d127e10622faca5314a2019c2748780894f17d444e413d827a04ea0cec29b0339127e24f8ab10c4e227a24fc359122a1d1c1d08a27093e129c489889c86870d0c32686de922b189c44f49138842190c26b490b852606fc521490981862832483c89b1586163c46a49018eaa160a3ecc1f503e20b622c2c89d03ae18ec2c2436b86d6164a2dfc2d507e216fa131c7d904c5205644c83f9131514ee33e89a68497228c1258814859f0b3c29d4629851e18a23bac3930572193a3b6c76d0eea26c45f448f98a42177a3c3c6970cfa04643c348f584d200ea478c83713e10fb61d083ec89af11bc3c784d691db188c22e885f0a110f3612e83cc91971a5c46548eb8486131a473c381095d237e35484b88c03019c06886010d5d235656685a091a726141498628919f2cfc2c144518f1e11440f547d7913e18f42b447d58fae258c3ea48cd913e18e404948c796422cda380c8210e0122ee068846a88c714fc231486f906a21ba432ca2110c912de22e84b6800706a40014085958a226c44c8ab1010922de41888ea915320cc08a4309885a0c2412a46d78dae2262449c8851149178609786e6830f225c31c846f030d119e12a88b508ce17820cbc89d0c7211bc0cb488f8f1e22e23c3c87109bf09a453b419d914601ec1cb819c889b225c26f8787089921d631e86b0818f15640634085829a0c1a014c085005208ca437c9d9113521b603385990822053a424c32d12b500b6196802d06551b5e20284d08d0f21cc437864e815303ec07b80fd10e202a22eec7110e2a0c0a01ac5af0f6200d21cec8970f2211bc09a4237859221220d8c1b10366171a0d2c2350446154a074c391073a069422780e9046d06960d28686861f225c3c7830e8b171b5c44c41738bba05cc261445f81de03b422f442b8bd6227220ac89b082a162c215447f916a10b423f825482331ebc08c476788de21c43b348698082164442b48658b322a340a74861910e227a42dc27b0f221bca42bc82f0c9a2042294c33b067a14a444c4851914e10da424c3351091213e44e889b08e6119c43885271222238412a88330cea1f7a424c1c112e1211e0e487228b8322742928a070b821772378c6f111f10fd61fa8413055d0f9e15983e7113121061118900907f06fc1d942838782075414145db8d46176a2fec8a50bfa0dfa41dc4e50541199633286c6907318dc2b4481b90e22272092c27502f604923b2c2b311310a0e12182828acb07242b2455f8216256a1b5c3a10abd08ae115836b113103ae48c88fb01d50c0e18188a48e27242c44e45ab890611643bd84d90a8b101431384b68483090456b809913362ac455788f115b113e62a284f8835f16ac0d7435f86be0c1a204c0b90ec90ebe20488a2808f011c44b434385de0d0a1c7c3af071d054e1898152869f0d3c45246eb8dd6227a368c8b71149142607e850887b71b441ed42d7855a0b5a1d8c0cf07610cde06c83368ca71e2432940418156010235ac2bf0f6620c4524411d8c4e0472187c30f112d154e2a986b48b6716cc44f43e783820f9a02fc71300bd0de61bc88a489ef221c44f41198e1e04620ebc89d09ee1772017c1d7005d09a6389826885570a74155426384c631021acc3590e691fce1e081c909c5007600e8019029d1fa6011801f029d040608082348daf00e436b43cf81da0cec1e7419d833a228a3edc871129d1f6613287288fa7215c42d88b08abf25bc2af47d1914a14bc4464047854a011a3e4c2bf11150b0e161888a8f6f2264410840509790cde44c833710421eda182c0fb06090a36146828513f9194e3c8878f084e241a131cc43019a098a182c8970102095423283048837225c20d84910ca51f1e45181a70fa106760ce82528f6f13fc4be4041905e01023d5c8a3072e090c12946ad8d5a227a3d4c89b03220b5444c80030f4f15c409ec8ed02791e963d982bf105e0faa3c9c87108ce27ea257c623095e12c420084571065146628c87348f172264313853f12791dfe17b889e8ee709d425a84af00fa0a74129455f9586226c44c8aaf0b1e157a29bc7b1106214da34ac08d0d2a1902221c2370346110a3b8cc4d0a1d1d9e3c5843c80cb0cbc1eb405180ca01423b2c5230a9d14662a6889b158a2b3428c4755960e2274591857e8c5720dc315474b855a))))) (q (q (q (ReplayFast.packedGroup 6 0x115c27385448ebb20bc08a45d38ba617444b04643979e100c2d68642881f0774207475b8256048c25b4673858e0f5a2e5c123096917262e485ca84b7228c0d3839104b5172e2e588b50ce62582129c8a3034e0e4412944ed8c7618c40fe44918172033c24844cd9146305c2f88c2109991396272853109da0a823abc22f0a2d1d1e24788b08e770e9c1d288ae86c70d8c451473580ce053a395c94f15fe1d5225bc623096d1bd6452852f06f11bc611a82ef140d0db629f836c80a3228c1c8828b00a11ace3c787da8c27184c1ba81768d5b147c3fc87de82932f4432440e9857e0cbc0a480e8839f073c08985188d570cbc52f402f856600bc44c41ab86aa013415281aa894b129444f46a183921c0a34dc3350dbd1a6604d892a8d2708144838ab0893f2b0c24f467790ca12aa321cc4f18720a2628b828913622f92317c0ef0a160e4442a4617856e23a21d0c7b30572083a102c3a10b42081447983ec86eb1e441ba890d04f504f609e889a8c271e240bb45fb8aaa152c2fd445b8fce20cc216845b098517ee08d889a8093095441980488b7b20f41a182288aff16844bb807e8ad312ac4bb854c8987228c42f872a894b189c2b444918aae189c355448f84e21d6c3ab825486270f0418986ff013e09da240c6f511690d0e58984aa8683227431b84c285b70b7c47d82da82ff073414986a511b502d60bf823480f7221c03d407f816a168410288f30a5501ee03f8643114a252444b8341158a2b0c1a1889d00f616a42de894c86870d045628643114a01fc4a48897113214fc44e85a90b650d0632188a500fe252451d895b159a12941a085a1040a05342474341894a120459f8643114a01fc4a48a3b12b6154c3b083410b0605e41a18643114a01fc4a48897113a18e42d486210d5a024a1a1c89915620d0a247caaf0a550d0e0a6852b0a0101ee32188a500fe252444b889d0c7216a417b81bf06862f1c017809305ae1244247807b0862097c01d44a58c86229403f8949112e226c44e85a90aaa16ca24fc95b159a08144838ab10a55120632188a500fe252451d895b0aba129432188a500fe252451d895b0aba225c1a18bc7158a2b0c24f8483126e046c08c87d7090228d2252cacd0b4208142958aaf156205344834471927628f2204c75d08e1082e2a9855d0ec2253c252407f910e0a4c2bf8343178e190c45282f700fe226401c889d0b5201ec134840903920cd413c805304151026438867d11320e6c08c833b02360e4c44d84fd0f62102203dc293114601ec1d481dd0f5501fe44e86130c2e221c2bf8343178e190c452807f0922123c41788210d2e16442fd881080ff01fc59f8a3d12b6154c2ae87610682253c2c145fb839229542fd461380fe2cfc30986210a7e186444e4613958a002c2c987610682253c2c145fb9402228a0dec95b03790a266008288853f300414f42bb98020aea2dfc9d30ed916b64e98bea8b3f18bc3b64217966a085a114cb35045109061208b0a8b270904586400b8482002a04cc0991615157604c8b0c8aa70264005422b845615722a6c22b0b2514d61158b0887430e8429a45298742153205ac0b50a69146615b8848871f16dc2da869286bf0e3c1af44198f5e24ba1a6c34d11350436086841881eb03d42df4451910e227a1e3c77511490e76152839c87630cb4294438d81720ec219bc8851149037608380dc844700442cf41198d360462020c0b90081035606a833683cb1c3c1e341a58d32154a02fc5ad00bd01fe0d2857f0c860d0c5e386130a321cd403f838d0b6216bc51a822300fe10844528887106a11440f28a5c88a329240e48a0108a2228a1c6c6130a321cd429f807f0c4218f445285691242123c34b88350bf620d434b84210c7a0a4c17b880b03921dac500827912aa1bc446286b31146094433886b708a20e3443e45fb8b2229220d2c897147a02d42a685190e6a241c29f8621034a121c30c889c834b0d0c5e386970c8622944438553106a15fc0d2825f0d42164452441a58c8622944438343178e1a5c2a98835034a19dc2fd85911491184e31184830c2618f404985b10b5e088c0d2867714b9184e45280b514761d1c03f873b0b6216bc3098a350cee221c41085fb10d11cee2418623016a28ec39d80928bf7202c3f985fb1082228a39dc4c50e7515fe59f82ad012e225c51d80b50a9a026444e8b130ec616a431c83410b0615fc28c887b0e6924060d4802c8dfb1dec44c87b7080a1bf2350c1c907821a822fdc25103920f042fd87028d5b120c44b4643910a227a238c76108e112962c1834088e324041a04343913a0d0c59f831086870d0c558899b0132252c39a80b5147a1d1c321800b0ec22c2c3568afe8687254c04c82410a9a2b1405a8a3d113e11c429f84830c7a189c151889d0b6a16dc48984a5068504c6353813090df21bc44d495b816a1532098c41d0261254e59f87630621157e164855e88e3227c04c8241133615345628ab1016a28f451d8471114a221c4a4494f913a2c4c2f588c6929b11bc4388a1a9297002c58687608aff2c34590857e928326d44bd493f854e09ea49ec89f127718e435647639626227400587630ec217ac57f8b0a926f228c121829a87bb06a432c40dd81ea03720bec3dd02f924d622388730d71249649288988ea7075452141718ea605c435c482b861a) (ReplayFast.packedGroup 6 0x2abc295887f08ae2cfc03685171872313c20189ab079632dc17682da82272214452406b91461dec03588a50f6e188c44c854b10421514451877b10fe117420285670372035434b8191009e044c1288165112214b41d786fd10b219842ab84b702e21dec31385ab084e245a0b8c17109d208c405d84610f2222e2089c8991042152c3d287b70c461514451877b00d62ad42028611111212dc14984bb112e236c0e581c5069d01ae451871106c501a60348885114901a602888990aea01a415988a3113218bc22240698da61b6c44c80d50a9620842468811110e18443d787a51132013c034811304fe2222034c8a304860a2c034821504220a02034c1910486293c14588b3113a016431c889711b623fc035806884ff242c44b406d8c1201b424b426f87f623d2028c051110a22920b0c2a504fd050e223873880a30bdc028406d864e0a6c5134051913a0144451826900da23b422e8639112e18ec44385750322188c02780c7110a050c12e85db105e155c11a80ff082621fc23f82cf085e05840e2852f05e204f417a830105f905863818160848f06340b041eb87aa23920a1c8ed08ba188c44c854b13be16b2028c887113a18e444b84e3037e072c0e281cd0c7618c403680510c461e84417851d110a1bd440c867d105e21c43d0867914e20af43dc84c90f6a1a243c2814280130e9c154800880db01b4451889d0c72225c44384e30516090c0e681bf038a096c084806d1146221c44e8639112e138c0e581c5110a1f42084c2430f660b1c15c8a8f0e4e147c2e8894304fa20bc33e87910bc21d72083c30d05b50386304875680db0384443889d0c72225c036810702121ecc16282b9151e1c9c2e88943079a19f4399410981c201b40848107085e2214266406d913a18e444b82690c7618c444380e100a222642a581eb0f6601b416282b907421c9c43f824683d715d456284c5155e14ac44c854b113a18e444b82690c7618c44438c570be21174651805119b62f1c616800b12b62b342bf85930ec2188c1a882510486305c59f8311110a341c417867d017e193443f8611129e160c2cf85130f2a270c0f586cf0db2242c29e85cb0ea21d341dc842d103e1fb413741eb8cfa21c417c882f11322f6c51f81eb02ee14f428287510e9a0ee440f82e686a322642a5889d0c72225c134863b0c62221c070845d00a2221443f80bf06a206bc1a78257004e1644123426f8b2e09ba1a8c001038a25b438188db053a1242173c59706a10a265e7828882c31be425640e1913a18e444b826902c215d4027825d0cfa134c128824f085e0d8446480e101c606441f880dd02760dcc17382da81c3038c33e882f10e21a0c1c980e105b60b5448a831900622aa42c844d38cfa227443888870c72225c26987b3058a0b1c15c873d151d134e44e888502c218e444b825d099b1a0c18144c7898e0bb4523442b8d061d1220ecc17185a28fc28b8c39099a15ac5f28bcf085628c21a3c1a90ec5058602888990a9605843d982c5058e0ae444e86390c6218ec13480bf112e221c43f8727048f21c4547867d0c9a17444fd868d0f220ee41e982510d71058644e8639112e09a431d86310aea2b142628aaf0a5622642a5845d00a2336c5e3895b159a15fc0c88623110e315c0b082510486305c442887f0c22341c59f867d017e0d8432682470db2242c50f853d0b9609543a8874d0772141440f84d2848f19f41b08871105e328c61685f1158a002c2c98761129e0cfc2c1859f0a261e544e185eb1132013c5ed8a3f03d6178429e85b9048e22640bb853d123e205c1dc42478a621d44280813f068e091a193c50110da14d2123ccb7048d07ae43885f1185a1b2c3c28bf30a2e30e46278403135618fc655850f189630d4610856b17ca2f3c24b85010b322884384859d04aa21642f487f104e1058644c889d110e18e444b826908ba22141c988050606056c0b0898511b61c0c14e87d9092214544b68001069d06be1c9874505fa058417682da82871a1445c4113883a07aa028c3c1110e251c40081c902860144089810b1132142c311845d0bb622740d782690bb1044e45184e30f8d01460a1810b1132221c37f832702260724442805108ba227431c8269112e1a8446d829d092225b4000834e8a8b04b409185668287221c0e48807101a21fc44081430a8a0cd42af889d0c72031c44b87f3114623b413481e5046a104c23fca710b0e0e0423f45458286221c4a38623139a227431c88970fe6228c22e85db035e09a411a41438392202c403887f110215d40c8804f00a20afc28c802d0352068c33e87630b4622743188269041e04545478871046a066416a85d10826050c4fd81450f0a09842a282548b4701440e48519057e00b40d487630cfa069c22e88011016201c4a388810aea0644311804f113222743188269022a2a3c438896d03320b542e880ff082610b40a189fb0ace1d0c2d187910f0a1c540fe892280a30afc19680508ec71c3c20c4051839201423aec5a50e811aa6280883c8bb3226442585d88b9704ac2e544d5825a048c26a44c5947a131451d41e78ab209a421481e681932264285844480c7032403186a88bcf221445245ad90be1e84285881d0b8e179c02442898b5a0a2225bc77b096d15162cd875c88af332466583b708ae1fd43bc406980d204ea22bc2a10a62)) (q (ReplayFast.packedGroup 6 0x283c0a7414391460564124819c827f100c6838406810f04a4043413b86960b24089406980d22c72091c5a905ad045e4178a70800f186c31885e3000d044e085869a815f0ae437f834b065a1b7a031c117113a044c057813b00c502be08b889d022604ec44e811710e2002c2d488a70196012c15c88850912121c0898623035e09441e382b90b220bb41b882db01de1bc43518763047a06a412a829705c20cf426a4063822e012c15c889d10e216a424484870906225c089800b0c46032c453806304a20dcc057825d067610bc12f83d7068e155a057c5911132152c05f896d0c9a1d8c11e81a904aa04b4091813f0a89018e44e811710e2002c2d488a7019619f4417804b0572122424385910906225c442848b055a044c22e862307a61e4415280af141610b412a84290ab202fc2e0852511321f7c19d82090426131c031413f8ada0cf450c413b818e176c2ab412f84ba10ba031c65900c622e208bc1170b52227208bc00b0c46024a089c1130916221415688a300960ea40e281cb0de9044e005889d0b52188c04940c1906622da02cc8a510d6132a025c0c1113a121c24485910b52002c02580d90a4a1bc444e85a90b86075a025c0c100b2012c44e848911e90306005889d0b520302084c791028503fe0b9825480970bdc02540e98cda308206acacd0afd032e44e887110cd012e02585a91139032646e81d68177064c42e404b910e016400580bb009622744388867114e10dc34b88b90f22228c12180c1055a0f4a060c6230125012e00588a3037e012a05dc885114902de65b87290a62141a025c6230096024a02cc059110a229202cc62300b216c400584870125016617b888700b2227441788a3110a341c22e8c1718ae2f1c3118c2d14aa21c42f8867d112e28f44ad855301821ff43d786a30bb61c3c3b18ac500da24e4651836103522b3432382550afe04b42ae8ad90ec2032415680bb17b605dc3c883d3016e336c28e8b3f067a0c443c185130f2a270c589894f0b06107458e85010a56078c1e68aae8193002c0c540c1913a19f4438882f001629dc05c86ea817706fc4a482a5152e14da05bc1c9057e24ca057c5e1039a1a0454f853680db19f441787dd033205aa034c53512ee1402031c1cd153d016631180590b62121c005809280b3018c17b805880c722144524059848622742d4828b110e002c02c82ad09120ea445983d30b2207343c8867d10e222e4547882f022a04bc28f8213114e095202cc89d0016062a02bc5f50ad501460ea83c10f91002e30682f70c1e016403482b90016094402b889d00a218e444b88a304d21dec22e81910c46013c33e887106c218443ad8891064602bc01d826f088e03fc16b8063018101a644288a480c7032c25b400b80b2002c44285750322013c17e830105f604f202cc05711460144308889d105e19f40c8804f0c7221c43c3889701fe0fec04b84b7019602ec06087910419015e00585750322013c44288a501aa042c02b82c9027e227431c889708a201640ec81db0fa101661a588a50012052c0a382c90486157c46d8333050a1cec1c3838280af015c00580d5110a22940288575009e016444e805701aa2214028888700c607640ed87d080c7229431c8897048620bc46d829d051e18ec538887f0c22239a02cc7b3105e0c9418e8887110221fc30887a712ae0e040344057801603540858885114a090c2ba8191009e13d415f832f0a66227431c889700da0d2c031813f13820e9c09e805900ae0a3417580b7089e055408b82b480db002c44280d508a2229415f882f0cfa0cbc084889d0c72225c31d863100a21a5c121839110ee15d40c88623009e21fc308880b00da05ac08a82d50a3e0324477826101d104260ea836881ab01441cd80510d2e221445282430aea013c06a87b30f4a0ae416282c7110e044c44e8639151e225c08482110755042644e8639112e20841628243034e0a2c3d4810904b1044e2ba800b114a0ae43d9804f0f4e2a3c44e40d5910a229444e88870c72225c028800b081e138a064c82f04aa22f4465406d825610042f081a70f2228e43b940698fc21f8c12182d105a618a4257829d0ef2236c27d4017802e00544c28422801722642a580511132188c00588210a89002e034805100161edc06a80c8801701a402888a300da22642028889096e1edc21681910976013c44b8097019602ec3c880c1088e01a4451800b114a0afc39c843b0e2a0bf2064c48911461dec2ab84290cc20eba036c8a30ef6117444c84050c46214c38886350cc201b41b1812d0eb6249427f855680db226428281b10ad901ae2b5829e80d301a41b388a480d3090c00580510aea013c22280c901de0afc4428533113a18e444b888710160a2c46d887303220c84194831b027615c422782eb02d5002e034889900a2188c3db854b1042151403581130c22090c0288391113220842a587a50c462ad42a287b70d2e10140c8804f00161dec44484b7085a12ec44b80c5012e032c3c880c1088e22141c18873126a27ec38e86c90d8d002e121805107222264410854b0f4a188c55a87b70a8a1ca40348c2d0aea2b14262895b159a15fc1b38d07070603246518c571832151c5ed8ac50b26253c0058761119e0d143c185130f2a270c44e863b04860e4444c88210a961e9431184050ace06e422280ef19b6) (q (ReplayFast.packedGroup 6 0xc344824027804e226c0af862b1139057e44d889f0aaa057c44f8887114606c417b80a482bf225c241863d112e21bc44d852302bd029645280a509c506c6442889e83330d7c45d88e482a332b414640df835e15ac32080df01fa26b203ecbdb03320f7a014c6af0a99009e451889b004e0db4452889f0052069c1e7833b03c6155414580750f5610fc4c2807d0dca1e9436286c30c1618542564029913e0db401388870b76226417b88a3113606c40d3828b00ea229412188350a7e189c1cf837b064a1b4416382c5055a1c9c0148025112e0a040ff84210c7a1e440a8820d0c0506c6452839f048613d40d886970d6a0dea1c1c41f02010db6442889e849706a4170402786da227c1c388a511460e7c44d81a70aaa0e3444c83cf0676088c339828b0e4e092c44b88c90f3a009c1c1438d855a189c095889c870f221444f4383804a04721b6c36d114a0f0c451836d114a227c192815b02b2221c2ff4325910e229445181a707520a2c12181cb00ea0c921b8c1c907510db6442889e848b265c3b880cd09361a4203ac8a3048a01d20fcc89d113618dc2aa880b03f10da6279859a86cb16f451884a106c703440ba417d95fe190445d817c86a32c4c58e889d14620d942de434b8a521a4a161c40314961e5c4cb89c319561f0c65e8cd505850b9e66d82e6827f0a2409f43338f62083a18dc31b04090cbe66d86c086530a4c45943278e2e1d9a192c39111290856302821485e312ac39a8568842b08541784321890210d218fc1c50e050bae65182ea800f221c003431d8cfa1aca18dc97711a909fe6518c3504c2100c13f8a4b19561f0c4cb822b18860b2c3af8091140626da17ac8d90a26100c3cb8a4b081a0a1417342c384560b0a178c091059506f603f897703790bae655827e827f1e5446c89c3027d0b9e1158cd305870b2c360809084ff328c13f89450d8202441658395056b1f0c142847d196d0aa6655827e85372f6c3c180a70b3d0a3e1f487c0851b0fa4661428593561f0213fc9ab1985098661d8c5084a730e43cc423f8aa61d82115cd070e0d085668387368123341c04841b18a221e7a0d5c4cd114905be2c886f082d3116c451414b80261a62081c103113d04b6442889e825720e444f412391d62292004c3bf001104360df81aa8203122410a40e186da226a06ec91b113d0316031822a816f056408640b38d4e0e3203dc9730edd01ce070815480c7081429a405d8e022262003c007110a2292024c82f07d5001e0038937113a2952017c63909060982003c8970526025c0178007007209740c089090092004c127807300de0f0c05680b307990126111843f04062502003c89d112e01744a48bdb00f60a4c5e38a3d12b6025c49b85f118ae00bc6518899155e01fc2ae894f04d22214683882f0cfa21c405f829b078601240318c1714261b7461683930f221e343c2827f07a6237c0e581c50e2a093c66d887f0a5e10bc17c88c90c9e039459f82db0b060bb42cf8a3f196e0c6428986470f2a145c4e18c39016e14340b4816f000e0a82052c1cb03610176440888510fe251c4b9889d112e025c49b802f0526252433e805d0f221e1413f827d03ba1c541b080a50cfa20bc34b887106760f3407182c70ce60b741b980dd10860c6416a843700621f5447e82550fde1fd4095812d000e22c2052c89712920a4c44e8871012e226431088210f4a029438a824f018a040202ec67d0d2e2274438888110fe16a402e41019132208433e882f0d2e09fc30988b90d7a12a2062c1dd03be08fc4c240a58e06072c0e2834e80bb22e44fd8793063e0a1437686ef086e17442c2863109da0f24373404984860a3c06280630766236a017c887005e012402e8623113a16a416b80a5029606fc15440a5913a23b413480c70f42052c417867d0bb6193428e823505de20641c683c30202220423f8063059e1b743c883cc80bb01740a588a304860a3c3118973110e22cc091889c80bb052c4518243051e0174052825280bb052c4b98063110e090c147876f00ba0a3444b42a992920aa444b41bd837a1682154c293018e052c1e1863900c6216c49f867b13fd0a6e0e6867d0526193413f8a22852f1e8440988270a390a3633e882f0296018c06286dc84df144c3cb410388e214aa024c899005e152c496882f12e60e2c08186a3009218840a5866902462272024c8a3113a217c3d08899103a1884285854b118225b413784550a120122062c7910f12031213fc78906e900be44e802f1276225a017c89d110e0f142d4827f0f460a340ea8475005e0acc12782c311310a361e2889d04fe221c33e85a90f46018c04b829303920254218837504be288c417864d0db90a1644e88710196214213fc14b110e0f14451828f0ea6025c12188c300c6194c1d9426f81f60f42064c89d0b520322130c41709b6135a02ec28b04860ea402e883e84b3078411242498ad617d42a642319076139c27242158a9226ba108c6770c81083644b858d0c89051e2cc8a21028d076652984ef14a106e62fa808c81070714041419d8726067422141b1802e1bd20aacbdb0c120552041c0390676067c04141af97a22f940ab419d872624620ccc0a71515064e59584a7165105c601180210cad037e06d80df0c8d03f607d80fd0c8d059600c801b0cad055628b80a70511052e44288a4828f) (ReplayFast.packedGroup 6 0x1dec02e8275122e05040be404990420122012c24f130a0934128880d0dfe054c016819504fd00660ce88a50786009452a889f033a229444380250a96189c4178393112e0284128824f049a19f4438826906c200643d987af0f6216442ab8257016608cc07282db0632095421680310e8617442e782a2803300940ce88a50112227c44388970142094433e836104d221c41218c17185a09341278b3f147a315c43f88810a9620bc513852915fe026454e820f00da0454562864d0c8e066418d87550812160c0ca8019057e0b1c4648cdb10ae1c9c1e6825710422abc10b84df178e16fc11e8bcf0512144c30f80cd084a1cc200cc19d114a02244178897113e009444380a104a219f4438806d04d2083c3268195167e289c2948aff01322a74562831b0eaa160c204887f110204540cc83610c8e2a3c16a85f10486305c616824d147a315c2a586270726016c44f819d114a02244438c5710fe2204012854b0c4e32dc1c98ca3144e0ab439380e506b6211416d8111042e18cc66d88570b7e0064410851302e604fa02dc05b01de03b40728445155e085c2178bc70b7e095c5e782890a26137c11e8b130c3e099c04688010c92336c124405b85b6016c319427f83e209ea135c887014109262b580cc832b1e441528176827f2f1c09f40a1914a0e4c1bd82c5043a09a4438867d105e22941bd89d704920f4a012c19d113e227445283c3114613d44528243051601d42a58627105e0e4c192819513ae0ab401282570396028430388971022233435189bc84931f741d0806d0f220a9432687931172178434741f583ea07c44744231833e0b0401641f9862a0b720cec885113d051e292882b09f1037e12480de80af2abc44c8a3d00ae07e203ac8a3034e01d2068c89d0bba1a1c39f865d06150086241863906ad00765578a2707da2bfc1028b07163a226451e80d1003a28840a3846b00420bc447240d1944e0fb457f8205160e2c740684193947a225c513852915fe02643aa88c7033a06f40c98410842f2bfc5578205160e2264062823b042d08be0df825d044d085e5188987042d03366518253138632dc066421795fe16f45188713028d07e62b5815702e203f44328424819b3084066419d8a522bfc04c8755118e0d8c0de40d1895607e2014caff147a01fc5838b13163a2274513852901321d5444b82e3042e06742a6400595fe28f403f8b07163a225c5138029146208a4002817501a2153210ec8a5013e028429786d0805301fc5838a27163a28c41148193005107e651e8897144e23940ce83068113022417b889e8367026411f419994a6294435784f106d101d61458074819b30d406684330585057e23284c0811306640af8027113606cc0fc889f113a18dc45282b7069216240ea8379011216ec0ad84a5065622620fcc885113d06ce0af81990366229444f889b048613d429985bb10e620c40fc41b3910a227a0d2c5bb062d06664518a95113a227c134815f114a0e4c15f826a82e708c4426869c82bf057c44f40cd996e310406685f111ee09fa0afc89d06be009c0af81990365057e45181a511362274134817306be22941c982b902bd069644e88a304d208320afc555034a057a0b9c89d06be05cc0d98173004e0d7c0cc41b3914a090c44b846f114a0e4c44d852710e20f641a0821d0b7617f20ccc8a5037e221c27141738332221c0b94199913a228c44d8637112e120c358846f113618dc2aa88310a4e21c417985810bae177c0d9842d0af505ce59f889d113618dc4188555004e238c45f887118ae228c134835f114a0e4c10682b9070e328c60b8a270a522bfc04c834b0eaa08fc5e3833f0b06167c28988a30be2226c1af8c2d0f2a270c2aa889d0c6e238c438852710622c1c5898b1d04d2229466d8ac30b76010c4888173147a271412a80050332226c440887f0572009c11783930ad60d9457f8a2706962c1c58e8bc7061a1fac3f882db0b4e05741b58b2911ca0db21b2c8b70f5e1ec427e4199984230d44cb82eb0806236414481990b1e0d921c3c3c70bba0bb416d80ed0db2285444c436d8c82052210ec89b106218dc2aa85270b0221c43fe889708de1c142418881089a26f42c8894d087208742f785f710fe22c2058c0b10e090d7e442889e85cb0e7c414419995fe0d2c5838ac31136226455883ed06a103de57f8a2707da12ac07b4027913e226c44e8199004e20d42aa85db113618dc3d0838f109d03fe48780fe8333226c2aa8198851b0d344684199804e28144528199113a09a415f839304d7083444d8835065a149c438867d011e164445b830d0c2e0b6c0d480ef0ec60e3c2a7419985ee28140138887113622742348269041a029460b8aff144e0d2c5838b13163a22941c982b901d630b431b8c57106a336c2f88ca317b614a404c8755047e2b0c29388710cfa23c4470808f073228f42c888b7061a06d416d898901de03b444c8aaf088a163c1f68bc7095607fc19f82e5147e144c28b879511b2270c20182eb132e30d4610856b17ca06645e7415f906a21c433e8591116e057c1f5420d91362a74047859083ff0d0c10b41d983b207fa0d7c1af184107fe2988231054211643bb84b083b30edc11882a107721ddc37d878504d506c61c982b9020d06760ec88ba80cf019c068819c82fb10dc332825481ef1a5407b817c82bf)))) (q (q (ReplayFast.packedGroup 6 0x3a20d5c21b008d068e51383ed17b605e41008a311262289c0d081b9090904e65ed8a3f144e0fb408e820111b228c4201893102e6265c61a8485037203a2066c3ff0a6e04e4066419f986a100c0d1419d833e03e40ce41a3932e05ca0d0cbdb035d05ce6518172833f305c4518997097e06720a3c691028d06765ed824482e70aa415a8167059602440b7817308fa32dc48e41518af2249c1c4414787de05440b740a780d6029c0a341938816064a034c0a100d10576616815c8333221c44f4067937a019a0c9c7c305cd05f644d8ac5029a109200ac011002a196a0a5c00d029505e6294831b0695035624f895b01a905ce66a832e82df334c197416799b608aa0aec2bb04a5055e1ae879680c7018c0bc414f8a0205e20a3c66d053d01f60b3807c80af16a402b405d8b22017200ec01d113105064de816e827f221444f40218042225a00bc011002d00261a98008826f0d1414d41358b06102414d4131910e227a097c2a51005043e0878236823b289c10283ed0a022c7428b80730bea07aa088c55b03cd043616483e6820f0ae412e80450355019e033823481e30a940df822f01e2236a07bc627090604c44de88cc81e30d5402680f1035a0962075c2b9069e0bf40cf868b05d215da06fc42d07460f72068c13707c903362758448816b1a8c3538637138e0f6c01340a1837a0d2a044c885114901d628f88710fce20bc3d0895880cf14841de405b905e0452023c8a30772011a02bc8710a4e18dc233404783fa1cb2019c0c70aad00c623b80b48053129c2fc401d9562018c57f835101090066044819d114a006444c833b044600a444f8483003a16ec0ad8683113a080c019811d1199007600e889c804b068c0fc401d8112067400c8029113e0074237878f026a137431c8483114a0f0c43f8881004a1134452839306f60dfc3a287b310e601b4417867d0342166c08a402584a20c7200ec8a5113e22641e188a5004a0072014c19d114a006444c8089112e011c0ce88a50786067445280191132022444b80250112067400c8899112e227c00e889c804b01143a2401d81da20bc33e88a504ba0e4c438801d04860944127842f11460d84464884504d20b6c16a8915063200c42c880b304a90076368826b00e9006600c889f0c4e22742dd8057033a22941e1819d114a006400e889702b2227c44e8887014a228c1348025005210bc12b859080af120c466404784ba1a0a014c19d114a0ae417e82b905fe164434582570a5d00966518c57033a225c00e80a5114617c404488a500320ae46168c17167e2c4c0c98583144e14a457f81b3068a00940228aaf000a16fc2898795138605642178257015e336c44e889f04d20e4c0758a3d0a9616ec33e8871105e01245e38bcf0512236420182eb132e30d46108029008e20bc43886a30c9a05bc29280ef020e2562023c811067a019c2a6804703521d8c0a38556808f0b64474815d0d5a2ca44c48478805306744528019167e2c4c0448897008a2abc0028bcf049a28f444f8627113a056c0ac85bb144e04ac0498ac50322015c5f2864917b603dc0868047029d00960ce88a50032227444f8897003a0294451826901120ae40ad8159130a236c17e82b9113e152c44e815b02b216ec1c982ed05fe0b6c0fa868b01de054c2978a0710ae095c19e8235068e0b8200ec19d114a022400c882f113a21c433e8b130326289c2948aff03662cfc2c18345147a225c0ad8159130a227c4438c5709c6228c60b8269003a09441268377085e30b41b0872704ae097426f85910f0e2abc35187fd047a01b45e38005158a187c012859f179e0a2407b8cdb0a2619240ab80cc803b06744528019113a227c44b815b02b2261444384e3114609a441788710cfa00743d982c507422324036821d0c9a095c01483d2803b225c0ce88a50032056c0ac8089130a227c44388db053a227427188a304d217c460b8c57196e2c4c0c98a270a522bfc0d98b3f0b060d142a586271946034440587b10f5e20243fd859119b6155c12b80b307f2034c34184bd02f62b1402d8531003a2f1c2df80a081a3225c0ce88a50032056c0ac8985113e221c46d889d09c6228c134882f10e219f4107806d0c9a0344417854b0c4e046441081f30aae0fac355805a81a3034424480290e950346651819d114a006444f8089110e315c44b815b02b226142718c17167e2c4c0c98583144e14a457f81b3068a28f444e887100da220443f882f0cfa1f740cc8a9d158a12842b4831b160e2c7411485bf0a26228c2f88bc705121e5c4e18bcf196e189c2dd80930c620af40ec8b2b0f7e19043248157184210cc2018a4b19a608546678cbd1956265c6168c3481430a2461682f4805310a40ca4019913a00a40ce88a5003202841e1878f033a22941c98019057211bc098889f0c7200bc0684029833a22941e18019033a0de460b88a50e8a0ae41c9837d113e00a40504045859e04ba014c19d114a02244438c57015e336c126824f0be22c4c0c98c2d147a225c15c83931946289c2948aff03660bb417d82ff05b603bc07680e5088a2abc4c2842f0e4e2f1c0148045067e167c289879513862cfc0028bcf0512236420182eb132e30d461080df054a09ec11281e903c20b8206fcbdb17ca037a050c8a50572228c1e18a4e80bb08d4326823c8033006444e405b880a) (q (ReplayFast.packedGroup 6 0xc44e893d112e227c00b82ad0912121c2c8824305ee138c1e9833b0f2220fc019889f002e122424385910006227449e8897055a05844178243051601ec17b83d30f2219f42f084e3107e221403a804710e222dc3f28056808f226c052804a8067069c0de82e50096226a012c8990a9602fc326885707160bdc19e84e307a6069c3c881bd107e226c0258a2b05da048a00bc89d127a225c0018243113e062c31b889b00160d9c17b84e3002e04bc1d98791043a0f4a001c89f113a00cc00180b9019e1bac0058063113e228c00183fb178e2cfc513852909122274311855b0c322b140bc855d047e0c44019814d0172033c375800b0d4e04045588103029e160c2cf82af127a0f0c0238ca3147a17ac44285f1182e315c0128b13094608045298a31185a023402e4025913e000c059889d0172033c375863b0c4612242ad887f11461c7c2f98047127a225c0198257078618640c8800b004a20bc0268cb707f62f1c59f8a270a522b140bc855d047e0c440a686a702022ac4081814f0b06167c65185eb110a17c460b8c5716260804518828904de270c3df8167059602440b78a4b080630b446c406391320404353405d8512063c46c814901d2270c0cf405b8026027c1e6404d809a0d5409e80f50229011e44e893d112e227c01980251146000c24486230ab6186443f80b9019e1bac47687a10c7606441e1845d105e19f405981210b92161c08b85d307020eea012c89f113a00cc0a68a270a52000c24486230ab6186456281790aba21fc05c80cf0dd6002c31d863111460fec5e383c3127a28f413485eb110a17c460b8b3f105e19f435380b31426040436e848115621e14081814f0b060094438889f11da217c14b84c90e8d00965898ca317b628fc513852902f2157411f831100c6315c0d1811d086609bc1f08c2d0271000e02e88a3113e227413480250b22000c44c80bf085225b433d82ad127a225c15281bf070a11740b480bf113e152c451826910e21174311888110fe184402d82f904aa07ec29b80d107fe0334023844880bb227c451889d04d2009444c896d0cf602fc214854b00060ab40638591127a225c438845d0c4620bc326885700ba1d8c19e81a905ee184417c805b032a01a41c283d30396078c2174069905e09540fd85371425016e2d480ca804b227c00182ad004a227449e8897054a00cc02d825f05ee0f3202dc89f114622741348235127a225c01282a5037e000c1568033018e16443b181a905ee016a012c89f128e227c0018611114601b43be8777113e2274440882f006624f444b8003055a031c134859110e222141e18069039a1474012852512b2087c064406984ba2a7c5398068804b0a5433e8591085208d43b181a90e420a44012406d913e227401980c7000624f444b82f70cfa20bc12e82ad114609a42c88871110a01b433e882f067621c42d488a308ba188c12f83230a4a281c10783a1079a25640778791061a07cc16d80df11d101b621482350c9a01a43b18903035200943c8826d085606ba012c33b004a09f2034c67d105e16444388429046a19343b181a900b61e4408381ae80b70cec3a58025879a0b1c0718673122a0dcc4214003913e227401980c7114609a42c8893d112e062c318863b001601b40df82a50356227444f818b0c1e227c44e8033127a225c12e80c7067601b415281bf144e14a40c58637158a05e42ae863b0c62328c45182690b2228f42f588850be2305c59f8c57078621fc589894f0416160c00182950ef61ddc1c288db178e0a8404f8c2d049a10bc2cf8203031e097c0718495138608d465b87bf0cf6059c02d82cb004a166c048860102de128403481328007227c45189a3113e22741e1893d112e00cc036804d031618dc0c888a304d21644438882f0cfa04841078a8f09be215c3d387630ac2000a0d5c899017e25b443f8429000206ac1c28727017e227c2a5826910ae1d8c19e81a903c506ae33d80bf113e152c451826908ba1c7c023c82f0c9a1a34023821b04321ba2099ca4b1462190a090c25d009a0d5409e8915022b10bc078406d913a227c0c5863b0c62031c45182690b2221c42d4845d0c4601b43bb877d0242227c44e8033127a225c12e88a300da0a540c5800b04d2164444283c3022a236c0e283b3043a0aaa090c8990a9602fc4b6864d10ae1d8c346833d103e06a4392872111ba171c13880ef0fea0b7208ac24f049a10bc4648203122a2a4a036c82f113e2274019818b001618ec31888a304d2164422e871f022a228c22e889f0c4604cc38f867d105e2274019818b001618ec31880c704d2164449e889710e222141e1887f020e01b208ac8990a9602fc43f84290c9a284c34681aa80db228c107811500da10a4509820710b20882063c8a304d2031c0f3864c8067188c44d88310aaa18dc293861911c6160424481b5114609a4244859108ba031c0198429024106d645182690b2221c42d4816b12b20ae418681b508ce08243b1814101de0e4c16d416991461d3c32f41219146217c0f286630ffe130c0b48121085907ce29b8a7483d7176c158855683d30d8412a41e7818e079411a41d981a214dc2be41bd8a4e20c44388a9d0d7e2562031cbdb144e14a4102855d05361e0c2c185f500c5029e5ed8499014d06e617f8014835f01b40bb415f912e13640af41ad8292) (ReplayFast.packedGroup 6 0xc4078807114611740e08623007a226c01a82a500c20ab4308838503b1018601e889b0c46000c4078619113900f603d801700a2000a015c003002e1dfc03d81c1057e222c44f802b0bca226a015c00303821dfc01988a3002e01ec44f8887101a202c12a803d031a120c128824d112e08f42ca802a807b000c0e0877f002e01ec15f888b113e188c44d880f0c322272015c00303820eac1138053005500d644b848310e900ce44f800300f6221c3f98897127a227200bc033006a00cc001877f00f6005c443889e802f1fcc1b88803055a1e44397815f002e226c005889e806b03ec06d889f01f2228c44c80030566226c02b889c8067000c407880d1016200444c862d0efe01ec0198003101e200444c862d00f618bc26886d7007a1592019c8a308ba01f401a88990c5a020444d8033155a16cc093889f04aa16bc0308a34806b225c44f82b311360cc4556803504aa021411e85570c322272042c0030382094421483f9048d020600182b3113d01f6443889e80f704b4452401781f2005a034c899030200e4431401f913e007c44288a4803f227c003889b106a155400f889d0c6e2384047889d0a4e18dc2d482510486228c440867d0f360f642f2887103ae22842c88057116e178c3c2887f0b3501763d080c0803f227c003805d0526007c0df8a4111361f1444b405d910e227a00fc05d0efe227444f8007003e225c04b889b0c6e155447185a902fe0f4c3c880cb00d2015a02ec89d113e001c2d4889b0aaa18dc47186a501ba189441b889d0a4e18dc2d481d711060172036c77f059501ae3c882a5112e11bc0fb406990e219f441a86dd08f607b420f821308da164445b40638f221e2446f4061885208f202ec32111690166338896a80ab1e2454d4047869a282a022c1c700a900ce44d854310620542017c1a911d10096025830e804722943d6818300b1008644d852710621554047863711c206d41cc401d8276226200dc17101fa018c10840098462000a002ca310dc20172001c003110e227a001c00512e6000a002c047113d000e0028003001200643d0882f039a006c44f851d003a227405287bb022d00160018019113e227445181110162000c00c8009039a06fc013882f003607140e5852f113e228c17b889d14aa28f46168aff144e14a404c87a10a3a2074558820511322cfc3aa8135182e17c40c7814d003a206444082970cfa01d44388bdb0bda0b3c02289850bfa016c1d187911626178445c89fb0f26001441986470d0a22dc4ac85d5158a173403d848f0b4d0076442889e8037227400481bf0006006403a8897039a1e3c447846f10e207b4034889e801300242f3889e80130024443889e8013002444f801b05ee138a00dc89f05ee007444f8897113a11bc438801b0012090c145826510061e441ce8023010219d43a0875904b50026451889f113a09a4004854b0006006401b87a1103a215a004c89f05ee018400e80211132228c44f888500360a940048003113a09a400c87a10222083c08b87bb10ad008e3c8839d0dc61bca010c8a3112e295444e401f91361554478401b913e006c00f82f709c5007e0018019113e22743d088a3003e20742a5803704d2215a00fc0030032227444f88a3110a305c1cd8bc7105e2f6c62b801d04ca17b4513852915fe026444c8ab1040a2cfc3aa8583026a28fc6168a550be228f417b818f003e000c013889f05ee006c44c825d110a0114075401f996e161c31586af02fa021405380328013011446d8287059e03cc00480a304ba039c00f8023028a09dc02d8727059a0bf41d282ed05f60bfc082819b02da07bc0f0836e8037225c036801d04ca227444f80210c8e2f6c001801907362f1c513852915fe06cc04c889709c228ec0508755067e1e0c62b87bd0fd2006c2f68ab11422031459f805d03fe1824498806b02ba22146168a5508d200bc60c8ac504c6009200ec89f110e007202ec6a90119007602e807d114a007427182f7113d00760018019003a207444e87a11146227c2a5803704d2215a00ec05d00fa229400e889f05ee138a00ec89900fa229402e88a3003a018444f83c3128e027c058c003113a09a400c87a1022e083c3dd8856813f011416780f080c3227444d85271062228c438800300321e842ed8959113e09a404780b502821ee428e401d914617c460b8a270a52000c57f8099156208143aa889900fa229462b805d113a00642f68bdb004e01d412e80611312227c59f839b0b0604d45e38a3f0a2e055c1e18c2d14aa236451e8403047600742058931090a30d44cb828f02ce0b2c048816f0cd632dc02280ea811b0d0c114407d910a227a03dc52915fe026405087550b06315c0128425093101ce02085db0469009603988d90806102c2428c35132e0f0c147816705962c4c012809080db000c00c881d113a1e8444f854b006e03dc06b885680d3225c24183ac80c705c40b2817480bb017419b889e80bb01740018897113a11bc438801900ea19f43c78063113e00bc121828b0e82169412d4063913a295444b405d912e228c44e8a54809b226c41880b08067305c0d08c3504c200cc201866b0325011e44288a48067305c0ce402580fa051a00bc0db0609000e0018887113d000e44f8003110a2292001c89f0006090c44e893d112e005c2448487055a22142c8882f004a))) (q (ReplayFast.packedGroup 6 0x8c09580d3005625e44de859105da19343b183b1005d006e295800502aa2364201807900be068400d848512622f1c01688210d2e1dec20287b7086e01a43634009812209cc0448009012e225c18e40a184aa147c07283930b8a00a42eb409f805212ca049c51f0f9a07a2042c7bf00f605bc036c08500d90246449889e811b0564217408984a21c6a043c7910ed209ea00fcac51136001c57f82408003007c000408580c2024200bc061114a0f0400b401180c20042040c061002d01f644288a480bb018402e407b80c2059a03cc06102e501d6030830280e701841a7405980c21b42028c061146d013e03089da808f0184411403180c214ca015c0610c9d0086030837a8023227445283c1006213dc0068011030200e41498047112e025c3f986a11212228c029802b0041011e45283c114aa0c744518251111a003c3254031913a226445283c10392227c01588a3111a090c44382d105a618a2015c67d114a0f04031889f0a960724149803114aa288c0068897012e1a8413d825100560944438882f0cfa0254325842f04be19340ca807507260cb405780e506320b7a015c0e1005500c6443889e802f005c452402b913620dc4388046803b266c04c889d0eaa0c741ac4011914a00741e0806300222264410824311460944417867d1132227c34b88b90a961af437786ed10361d240bb87510952220430e401d914a0f0402d800d03920a4c13c809d0da10046452801111360cd4085882f030200e41e0805b001a018c33e844b009e20b43258113060610bc04388448023229400e83930021007615f88a4802322941e0837d06f6018c41a889f0aaa229412188a304a221cc44f869711560164039889d0c6e234400885b708da0c2a008c51b01f2229444f86370022033c20f89f308c60072008c8a50486228c44f80110ca200c2008c8a50486228c127824d04a20f0444f801100a200aa039c69710e619f440581ae80c71e3c213806280d31a5c35b888711721dfc4f440658d2e1aec45c87910efe0a62030c885113d017e61685f10459006600c82cf0465015e44b87191139004e44b849300ad00461c9800b00d20192007c00f0022076c314400d80960034009809b1251017645288a30286223202dc887113d015e44e8897032e061a028c0af0b2205aa025c3c10011008e2dd8022808b094438688b2807f227406c88f8807b227443884410bbd00d644b889d08de106c2ef4033857e0754391889e805300a444e402d930a077c0ee81e28057226c1e3889d10e618dc4a8828c804f1d5409a4007800e0002012c0971211008644c818100720cd42c58079008a047a00cc3930309002e0008018800f001c44f4009940a000c004889f00020064010800b11460094128824d049e00b4013810f11321e2c3138239113a21c450586d506c20172012c00b1146008444f800303920024164855500020bf417d830105fe227431b8025027602dc01388bf009e04c401982a511b60eac01582248067227423440258002155400c87a111320092016c0af000500ae0f081d2804b000400c889d006e0f642ed864d00ce155c2a0400b8006002416481c904860de400582fd02b6226417d82ff104a211a005c89f0c4e0084004800b06f216ec011c12b113900860018009113602bc00080190006002416481c9113604ec44c889f0a96189c3d082fd10e622740cc80370042000c2a5862700161fcc1bc88970c72114a010c8a3021a21fc13480730cfa193441785db110201d444b8557046a236c1fc881502020a740bd8275024a140c0dd87df07ea000400c866704361bdc36581ed0fa622c42e6848e802f0afc18140098002002400c889b0c562272004c13f002e227c44e826910e2000400c87a10006072433e882f0bb62a3c1078117110229dc16a855704ae02cc45484590042226408580b7085e0afc004834e8043000400c862707f221fc1c084b4802f227c451800b04860a2c00181c9002e227c4518003110e1fca00bc89d113e225c31c800100321e840018199100e0a043c8803e8017000c156848b06e1000600588a30046227c00080170016228c44d81eb0042227200bc88500061dfc00b82c9015e073c17e81b9069d005e00588a30046000444f8487002e083444e40178002227c2448487002e19f40258591105e00943c886dd0c9a083c44e402580060afc01580250016228c00082ad03921d2c13d86ff049a093c01681a903e21d8c2ca8152804b000444b8483113d002e44f808900020ab4015800307820dc2000c89f000204b44524001913a000444d86230aaa1862000c89d0066005c41780030056009409d8899006a228c1e081c90cfa017c2d480bf0c9a146400586dd02021e444b68001062500ce44b893d113900960128017000600ac0e483c1105e0cb415f804b006a228c33e810b022600b400481a90ec600cc12e889d10e2017c26f82ef0d4e0abc4f283f90dba1e4402d823301c6158c0948a928067012c0198896804b005c001802b03920f0441782bf009600d4451867d1132227402f8025017e193436e81010f2225b4000876306262402019c017105e00cc19c4035800600ac3f98897127a2272019c80d000500ae443889e8017227c311800b0125005e44f802b01f6036c07c80171136015c44e40178006005c028807a8057227c03d80330056) (q (ReplayFast.packedGroup 6 0x227c44389490002225c149806113d6011413d889d0c7211bc43880a9003610f42a885bb0b6a26f40358257014210c2001c00d00ce000c017811b1135000e001889d001d000e33e80610be2227c0178293113a221c52a8897012e000c3c983610f2202243bf827c8007328c44f800d110e315c00e8c17185a019c00f800115fe2cfc562889d00c2295451e80d5004e063c4e18bdb000e2f1c3958583147e2c4c4568897005e226c08d800314061e0428b88d908060a14036816f14960aa465b805f0016121455780051261003e017800d00c2295444b8097113e0a4c3d0867d105e221c2a5881d071600dc0e6885706ea288a006c00d11360062006c89d10e2004427b800d112e2524017400d913e0034012889d08de1ff4011400d80220f04017800d113e15540078025113a18dc00b8013011202a43c780210de61f3c03f4017805e004444b8949110e227a006c89909ee08dc0068053002e1d92009c89f007e2274237801103aa0f040078637005e070c00983c10b760202009c013002200bc27b86cc8027106c214801300ae0ab4194400f8782228c121800f10e600c2007c8a300220754121802f078201e444b81c3113a227c293800f064e00d2012c01103aa22741e0889f005e00940198010804b228c1218079112e11bc0e180250ae6003c43883270069003e12183c1113e00bc007804f008e21cc0d24025913e18dc0178655004a230a008c01d1146227c44e8637078200bc00c8837002216ec2aa867d113a21c403189fb14aa225c470890f1142015404486a0804b0ab446b807a8047226c31e889d08e601344de4017808616ec00b4021882a0c2200ec89f004607140e5852f003a221c0308243005e1dfc51c805102120082011c89f110e00743bf84e2803b225c0308a551139006e44b889d08de18e4379808b10e2133c33d8675032e27fc0fb83f28007001c44e8893110e009444b877f0006025c149800100562f1c011806104d222642a58061003a00a400d401d80ce226403083330c9a017400e402b809609e44c2815b00e100a640e87a1006e215a012c061113a295200ac00300fa027400480610a5e218417b8015004a12e2010c39300b6008402582c511a5009633f87910de5008e0128023112d009600388930726000c14980030002060403b80390bf6020c076870b02c622742dd80ad0c720b5c31383b48047000c01c818105260092003c0610232018400382691139001e3bf8893110e001c44b800305de2524033889b0006046c024859104ae0ff4449839b10421e941c98697105e221c001809711020184149867d0052008c127842f011a00b4072802b00ca021c03482db10e61b1c0bb874905da1fe437686ef01761d443ea861d031215ba014c31f00e5001e00380b90079001e033889b000e046c001400793fe0bbc44e806100761a7c1fb80851126221c02082570006001c16382c5085e21e414988b2800f21c431c888711260184001806f00ce226c003839308de21c40308003004610bc04680a901ca024c01485c480df01d403981a503a21f3403740298052175a042c8211022227431c889300ce226c00383930f66095c030800310e211bc04288710082095c443889300c2000c046852f034a07443e5806e810b01d42ee842f0152028407283610b8a1f2c04f406f80de12e2033c89d00ce179c44f4043854a010c44b407b854e24fc00484b880df1e44379406780ce01bc08d800280df227c31b855511c6023c438806100ce2264293883107b21644106895900de26f42ed870f083206a41f1406f909e03fc3fb82b9072603b416d406780f61a8c00182930d4e0734037889f0a4e20c40308a5510e219f444b809706ea288c2c8814100ce29dc4ac80ef036101ee44f85550a4e20c4030805d00f6036406b80cf0f5e215c19e839310e21ff44ac842908320ae4186824a80f7227c1c18831113e155403d881107b2164203dc33d0ff601ec1c1889e80f7227c4de83930a4e20c44388a8f12b20ae418683d909f208d2037c887113d01860308893113d0176417838a809f0f04017814b009d016e02d802e809f0f040178243072e003c027405b813601ba00cc02f00b60f040e48293001a006444b807b04f20274325805d14aa2272002c52b000901ee02d8019112e022418e889c80330f0401780950d42252404680108017002c003825d04460062019c3c10065013606780ab009901b603d806c80cf14fc0334045808a273a01fc0b9007d01fe0a8889a802300440174079850600ba00ac24d0029018649b802e80970b1c0308804805f012c001402384a21c6a00eca55147a2abc562852b113630b41218c170be22cfc0448aff003a160c4cd809900fe10242cf818f105e002c44b867d06c221c444f890d1946002465b8899162622b4002828911b20f840118403110e315a011c07914960214664853114060c6451080c3130e065425580bd0c82111c0d6853b18ae017a00dc0011946227c4438c57185a090c60b85f1155e266c044831d147a01fc2ae823f167e1cac2c1800b112e24344858137031e270c5ed82931626226433e8361049e002457f88ad00360224486867d06c22b14504889f07b20ae41c9882f0cfa21c444c86270046226431385270a96002c30a8489093a164445b830d036e0b6c077845f0a9e14e43ff866e8047) (ReplayFast.packedGroup 1 0x44f889300021dfc44e889f005e003404d809d110e000c4a48897037e002400a805880031dfc0178003037e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088000808000000000002000000000000020084020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088000808000000000002000000000000020084020000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088000808000000000002000000000000020084020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 86, 91, 101, 157, 207, 215, 231, 235, 251] 0x800088000808000000000002000000000000020084020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
