import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ca1d432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c728e3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x112a23)) (.fork (leaf 0x18624c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1298a2)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e23a473869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcf597242)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x151872))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x103e003fe)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d239c718a7)) (.fork (leaf 0xde1b43582b) (leaf 0x13c848))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc05792f0)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5b036)) (.fork (leaf 0x1a22c448889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf85e925a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10fe18268)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce39471863)) (.fork (leaf 0xd219c32849) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11b806)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e2444788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xf05d9256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd65a5348)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16629c51883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x10a60d418)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee39c638a7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc758730c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x12222408809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xfedf63ea)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3945a8a5)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101163) (leaf 0x114e2226a)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1121df)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3ec798db)) (.fork (leaf 0x11e23445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xecdd2254)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61d439863) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd2d9e33a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x107607262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c63867)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc3d802fe)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2644a893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf025c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe05b924c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3345688d)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe619431823) (leaf 0x111e1c436)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1d21c434865) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbc5712e0)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c460881)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xf45e1258)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xea1cc32835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12581a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10d613266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10ca17) (leaf 0xcb58f240)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7a0d40e815)) (.fork (leaf 0x13225c4a889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x108159) (leaf 0x101dfc260)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2022043c871) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xe65c5250)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394668c5)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11762744c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1388c0))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb155b2b4)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeadce252)) (leaf 0x1ba344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d239c64869)) (.fork (leaf 0x108a0f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd159b244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x11e88c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x72064)) (.fork (leaf 0x16625449883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12e8ac)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e638c69873)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdedb624c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a453889) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110e1a432)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21a433829) (leaf 0x125643274))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb956b236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023fc78881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de39c6786f)) (.fork (leaf 0xf21d439865) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd85a9248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1338b6)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120890)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xffdf83ee)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2022043f879) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe45c1380)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x17e2ec578ab)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13683c)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12163b272))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb5563234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214427811) (leaf 0xee5d53a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x109145) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822844f891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10960b414)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11f88e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11620c05803)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e42c839) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe25bd24e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3545a895)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x113e2026a)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d21a432849) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11d80a)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x7)) (.fork (leaf 0x14224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12d82a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb035e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2b452825) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10e615266)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22844c889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x102dfe3fa)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe75c738c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x13783e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee3cc738e3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe9dcc252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0xde1ac2782f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x122894)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1318b2)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xde1ac3184b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc157b2f4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6704e)) (.fork (leaf 0x12e25449883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf95eb25a)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63cc71873)) (.fork (leaf 0xee1cc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdd5b3364)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x110619430)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d21a433865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb8569236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4888f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf15db256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124898)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10ae0e41a)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee39c53867)) (.fork (leaf 0x1da1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc8589310)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x15222414809)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xff5f73ec)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe3dc037e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622bc568ab)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x10c163) (leaf 0x11562326a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(bitC h 48 0 5 (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ce19c31847) (leaf 0x139842))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb4561234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xeddd4254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x102145) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822844f899) (leaf 0x153876))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ee39c71867)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc4d82302)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2d44a893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e434859) (leaf 0x146685508))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe0dba24c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4f88f)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1358ba)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21a432829) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xbd5732e4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x5)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ea1d439835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdb5af24a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x10de14266)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21bc35867) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x121812)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1025fd3f8)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2022043c841) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe6dc6250)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be35c678c7)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11862926c)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb255d2b8)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12a824)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021c437831) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd1d9c336)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x15a29416825)) (.fork (leaf 0x1be2844f81f) (leaf 0x152874))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x106605262)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2102202402803004)) (.fork (leaf 0x16626c49883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xfb5ef25c)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x2bf))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11161b434)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d239452865)) (.fork (leaf 0xf21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba56d236)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2023fc60881)) (.fork (leaf 0x19e27c4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12c8a8)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfa1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x20230440841)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ce12266)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1b43282d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x111197) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x130830)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2022043e879) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1288a0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x116e2626c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21a433865) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb6565234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x2023f4768bd)) (.fork (leaf 0x19a2b44888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x12b826)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f821) (leaf 0x154878))) (.fork (.fork (leaf 0x10915d) (leaf 0x109e0c416)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xe21b43582d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc6d8623e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x14620c11803)) (.fork (leaf 0x13e2644b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfe5f525e)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x102a03) (leaf 0x148689510))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe2dbe37a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f636c5d89b)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11462126a)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3a4738e3)) (.fork (leaf 0xde1b435863) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbf57723a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4e01c)) (.fork (leaf 0x1a224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf75e725a)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21dc39857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10aa13) (leaf 0x134838)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1d239c72869)) (.fork (leaf 0xde1ac3384f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9611421803) (leaf 0xce595242)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1035ff3fc)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc838e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba36c6a8d3)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ca19422825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3cc728e3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x18628c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe95cb252)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x122814)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x131832)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c71867)) (.fork (leaf 0xda1ac3184b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5d03a)) (.fork (leaf 0x340580a012223846010) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf8dea25a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f63cc718d3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110619268)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718c3)) (.fork (leaf 0xd219c32829) (leaf 0x13a844))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb7d68236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2444788b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x104151) (leaf 0xf0dda256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x124818)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10ae0e264)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee39c63867)) (.fork (leaf 0xda1ac3282d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc7d8830e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xff5f725e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe3dc024e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c578a7)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x10a163) (leaf 0x114e22442)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1181df)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13623445883) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x123816)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x620bc1682b)) (.fork (leaf 0x1be27c4781f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d239c53867)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc4581300)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2644a893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfbdf03de)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e43b859) (leaf 0x146685286))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe05b9370)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17e2bc4f88f)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13583a)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21a432849) (leaf 0x13b846))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbcd722e2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x20238460881)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ea1d439865) (leaf 0x14167b284))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12589a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10d613424)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10216d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xcbd9031e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1025fd260)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2022043c861) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xe65c5388)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3946a8c5)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x117e2826c)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6789f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeb5cf252)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021c437869) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd1d9c244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x105e04406)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xd618c2582b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc2d7e23c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x79072)) (.fork (leaf 0x16625c49883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xfadee25c)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc33837) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023e440879)) (.fork (leaf 0x1622a452889) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11161b268)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb9d6c236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023fc70881)) (.fork (leaf 0x15e27c4788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c5786f)) (.fork (leaf 0xf21d439835) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xd8daa248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10c611266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21b43282d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc9d8c240)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x110197) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1005f93f0)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2022043f841) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x128820)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x17a2ec5a8b3)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1368bc)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023f47a8bd)) (.fork (leaf 0x19a2344580d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xeedd63aa)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3345686d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13be704de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1622b41882d)) (.fork (leaf 0x1c22844f891) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x109e0c264)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21b435865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc658523e)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12620c09803)) (.fork (leaf 0x10f195) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f82e)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe2dbe24e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17e2ec4f89b)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1d21a432829) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11d88a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x87)) (.fork (leaf 0x16224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12d8aa)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10e615428)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13766727e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcdd94242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1035ff260)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe7dc8250)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1a233c668cb)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xda19422825) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c6789f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x138840))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea5cd252)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23a473869)) (.fork (leaf 0x1de1bc3584f) (leaf 0x140850))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd0d9a244)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x105603262)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3a473867)) (.fork (leaf 0xde1ac3182b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11e80c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x6a054)) (.fork (leaf 0x13625449883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12e82c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63cc69873)) (.fork (leaf 0xee1cc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12689c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xde1ac33863)) (.fork (leaf 0x1722a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0xce19431823) (leaf 0x110e1a268)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639471863)) (.fork (leaf 0xe21a433849) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb8d6a236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023fc7e881)) (.fork (leaf 0x19e27c4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf1ddc256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de39c678af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd7da8248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce31c53867)) (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x120810)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19222424809)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xffdf825e)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe45c124e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17a2ec568ab)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x115623444)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19a2444688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee5d5254)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3946686d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x103145) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10960b264)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x11f80e)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf225c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e434839) (leaf 0x144858))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12789e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de33c5788f)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11361f26a)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d21e434865) (leaf 0x128649276))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xbdd742e6)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x85)) (.fork (leaf 0x1a224447889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63d479873)) (.fork (leaf 0xf21d432835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x10de14426)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21bc3584f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x121892)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b22644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x102dfe260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x20220438841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe75c7250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x118e2a26c)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1922a444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a8a4)) (leaf 0x1ba3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021c434831) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd259d338)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xea1941a825)) (.fork (leaf 0x13e26c4781f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c638a7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfb5ef3dc)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee19c2b837) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x63e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x111e1c268)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xe21a432829) (leaf 0x126645274))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xbbd702de)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023e460881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf3de0258)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023c4768d1)) (.fork (leaf 0xfa1d439835) (leaf 0x1428d4))) (.fork (.fork (leaf 0x107147) (leaf 0xd9dac248)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda19426845)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10ce12422)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xda1942682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xcad8e240)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbe13c0f80f)) (.fork (leaf 0x117197) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1308b0)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2022043e841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe5dc4250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba354668c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11762726c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21a433865) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb6d66234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44680d) (leaf 0x149862))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b8a6)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x720dc1a833)) (.fork (leaf 0x16629451883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10a60d264)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfa1b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xfedf625e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x104a07) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe35bf24e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da394568a5)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x114621440)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c718c7)) (.fork (leaf 0xde1b43584b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbfd782ee)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5602c)) (.fork (leaf 0x1a228448889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf7de825a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3cc69873)) (.fork (leaf 0xf21dc39837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1348b8)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xced96242)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x17627c4d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x103e00260)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x129822)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xea19422825) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1754285453d9216238444c891e8a77002448888a311f6249229cc73513ee1ce229bc82910560eea29ac7450e7e0efa289c8fd129514363d5850c8a231f943ef89568a1f0ccc19a83b48a1b1ebc1df450b8b8220ac2d145098c32278c309450781fe04041de45058992126a281c75f0ec60eea280c73712890b9e4a3878b05ce1e3a188c30b06220ef227fcdbf1b9d10a62148c2089fb10a460f44fb8852307227cc429183513de2148c1881d303a459b44f581d22cd2279c0e9166513c60748b3089df03a459743f987f22ca2276c3f9164d13ae1fc8b2489d30fe459144e587f22c821ffc3ff1615138e1ff8b0889bb0ffc58344d987fe2c1226bc3ff160513562368aac89a711b455544c788da2aa2262c46d154d130e13f8a8a887f10fc53d44bf887e29e2222c44514d911c62228a6a884f29742388427149d12d62388a4a895f23f43738868895b021c1d980f089570b2422b44978ece1dbc1d58384892718644eb86168923161c48b869e891f0ca41da448d890e122e2df86168913251423e82a905f911ce30e85b10c0d11262cc859b12ad10f636988790de910b66198c3505571ba41558944885330540008c1688270efc3a9875712ad0156078805501ed0ffe57f83c716010fe658e85c3163d0f96586898d161d0a0659c8b3b02d305a42ed893e81d32cac1e98b2c81c7038c56b400b80162b9c56b8281001610ac2368ae701d22a745568abf00162ba45638ad085032ac44c28ab281d32b5c54989771529002e23980e908da2abc2158aa108922a4421f8a8105020fe41ff841308520f940058dcd1b962842005c00b143d0f961f28a2c885310b451b4413885229121ffc41314a90fe61fc8a64850310f453940e988da10ac13f843f088a2b0c5628ab115662ab454e8a9f15262a3453d8a6d01d2109c1ff8a4d149e292451e8281147503a652e80e914ad11ce5638ad488e311c451c83c1147511c61ff8a3c88db2a8c1e88aa4885709fc2248a8e84ff11b4238842b084e0ffc52f8a6114b229345278a49147a09fc51d4471888a29ba236c43f14f911262248445087a29c2224c43f14fd1116533800314d110fe53a83c514ed10f61fc842b14c50fe620983f914a5104e2148413148510a62168429146910b6216843d1b963724507443d80162872216c3e5145510ae1fc842714a10fe620983f91481104e2148413146510a6214842b1b92371c506442b8016286a214c3e51451109e1fc83ff147d0fe620983f91461104e20984271b8e3714505442780162862209c3e5144d0ffe1fc8a2f07fe104c6e18dc1140d104e0058a1487ff0f9451143f987f20ffc6e28dc314110ffe0058a1687f328941f2c9391441002e49a8a12801300244e7800a87c700244e6800a87c300244e5800a87bf00244e4800a87b300244e0800a800f00244d6800a800b00144b3800687a700144b2800687a300144b18006800700144b08006800300044af8002878f00044ae8002878b00044ad8002878300044ac8002877f24ec49b8952877b24e449a8950877724dc49d894e876b24d449c894c873b002c49980088737002c498800886f3002c497800886e3002c496800886df002c495800886ab002c4948008867b002c49380088663248c005432d9236002a17bc90700150bd6482800a85e7240c00542f1902a002a177c6f3000d0bb6378800685cf1bbc00342d18dda001a166c6eb000d0b06360800a857f173c00342bd8b92001a15dc5c7000d0ae62e28006856f15ec00342b58af2001a159c577000d0ac62ba8006855f15cc00342ad8ae2001a14dc54d00050a662a08006852b14fc00342918a7a001a143c539000d0a1629b8006850714d400342818a26000a13fc511000509f6003850f000909ee003850d000909de003850b000909d60038509000909ce0038507000909c600385050009099600185030001096600185010001091600184ff0001090600184fd0001088600184fb0001081600184f9000107a600484f70015079e00484f50015079600484f30015075e00484f10015075600484ef0015071600484ed0015070e00484eb0015070600484e9001506fe2728008837b138c00441b989b200220dbc4d7001106d626a80088363123c004419f891a00220c8c48b0011063e1e0800882f70efc0044179858200120adc2bf0009056615e800482af0aec0024155857200120a9c2b70009054615a8004829f0ac4002414d850e00020a5c285000105261408000827309fc000412d84fa000208fc27b000104760ad800482370564002411982aa001208bc153000904560a8800481df053c00240ed829a0012075c14b000902660a48004812f047c0004095823a0002049c11b0001024608c8000811f0454000408d81320012045c097000901e604a800480ef024c002406f81220012035c08f0009019e046800480cb022c002406380d60002030c0670009017e032800480bb018c002405b80c2001202cc05f0009015e02e800480ab016c002403780b20012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x60e0c1893e80d3000c034417f82fe24fa0c2c185127d061e0c3893e8b470f1c2d1420f841e2502106c20d128109e600382788427084c4a042ff85fe2512303c607127d1806300893e91070f8c48f4307860e251217ec2fd128921fe468894a90fb23544a548778012249243ac8cd12951a6e34d89428d3b235c4a5469791a6252a349c8cf1295127624e894a847f08fc4a1451f878a153a273c69d1285137634b8942898f1a4c4a144458012139a01fc03f0a3e24fa052c4dd014a2bd45768aeb020e24f2052c4c7127a2b1c5658445156202945594871838e2156131824290a3250c34a89e90d3106060c0893e85af0b5c16f83b4816b02dc05a83b4909b0e643f18388908b245c1c2483984d6012c078483796da18945b74835879a0ed228ac3c10df614bc28a448b8c3a122a419c509057218841df48318f6a1ef44ab47d38fa6296a259c4b31b2520be2598d90898f131c570428185022a1a3e2c7c5152d209e0b2816b091d20864a0808704d6082a3c5c9470dae1fbc3c5481788c60f0c227481583e6263c0fb47938dae1e4a406cc8706263222401ccd70f6233623fcc05507791f5e31981bb077e1da600283bc8ecb2fec1348bf88d732f345d48bb089a7321c3a38c8889871edc4ab4487870a25fc1c7446d8d6a1a4a215c5870d250ffe24388a912890fe647088dd12ad0f963d687a912ad0c0e4698761128d0a5628c872084d31ae41348942847b08f44a54287850e0a5438f427f8606251207ac3c10a2903a63b487650775038e07a897501f50386643831f1911002e1f287d701d20fe421f8b1b07fe134c261800b04fe10ac2368afb15d62bf45588ac701c22ac45758a83017e24f2070ca8b153e038c5588aeb01c22a4a071caad15362aac5608ad101c62b8a261c4c315762b1c56744d3958e134c5688ae500162bf23ebc16d16890f965ac8b570fae2d1c1f28b488faf10fc58b84ed09ea138e0b68b42887f138c3eb84c715ca10fc2698ad28faf2be42638adf15ae2bdc576898715d5131e21f8ac7159d11162138ab6887f109c2618abc884f131c3eb87f9087e11143e984268ff30a0454447d78f8a2a623e9ca5700a629623e8cc07000e30223e6cc41000a310a3e5cc4f0f96313c16e8c508f97251437e8c508f8f34241dc8d068d83358c2328d6489671b046c784b31b191b06360894a8bc336bc1f18db089ab36dc0048db889a7130c56084d50f8a10ac54e44c389a6178414084c28bc31f1454d4281950624f403a8a8482db2ce40b68b390502250c2f08b3a82db24fc0b68b3a8417082c4a047c59526022454a47c39902325464b8c87191231ec4dd8c708f430f441de479f854a0b5c144479d92961d9c3a946d58daa1e4a3cdc5bf0c291e5e3f687eb12ad10c66a584311a991e564a385570f821e2214cc61305720a641df4789928e1e244ff87908f131e244a342b98c1e0ae43094787928203b43c2c07f07791e0666b8cd90f7e251a3bbc1bb02fd1dd64a588cd13fe2352247c325091d085610a8940895711f425544a18942252a3b8c94506220ef4023855a82a30d440a883568c07180c49f476f809a0bf20b4c1690bc2250a3adc1c903960ed23a9c8e31036235a3a8c219026207da233c1450415108e0e5806c824b08640e4812503ed10864a2873110c218421eec4630796101a055c42108460ef2053c0a701560ed21edc3dd07b60ed222ec45d08ce25523a6c7510eb60efa3a4c9470dae1f8c3b388e304231e2c4a340ed84160844076873984360ef239bc8a70c1d1cae6a5887d1a991c763dd87c1077d1c6e28687908de718b44ab41f183e225c40fa46f188aa26e422745338fe21ffc4ab405380a614cc4a246ef85460d9c1a945b5899216d2376c3cf089d18fe1e7844c8c7b18fc31e89568dd703ac1de45678efa159a374c6ff07751b866ca84d11b2d1b066c68d8f11d6251a35dc61713a61852340c87f1106255a018c03112790c0618089448b9b200c2e6467b96e62e22339cbbd043e2efa2eac5d50a8119be40087dc8ccf1b2c3c846659286175c34e46638f26251a32dc8ab0c91196637388a70ae908ee11d89428cab12dc0fa4653886e2552328c5dd0c9716b42d145cd8d7a1732324c44d13861142246c485091918de6bb83df1af1182e4d2823a8c0b16b41dd45ff9a963534444888b077d17e613580fa8be325cc07a45e991a227b446b45db995632fa2e9cd1307b234522e7cd990b9d174619383848b5316a46d145cf8b5236822a4c5d50b8215222e6c9111249172e47d88f512ad08f625289a3093508e64a1823d134208e22e4c91311f61aec49245c790d6281443745c58bae1abc30f86168b77187c3118956884b352c2128d4c8b731cec4eb87388b6b073425345af8e4227ec38f45a99b3a0f846cf45a18c9e19341dd459f8d2e27b434e459b937a0e1a2ccc89b0792113a2bdc60f13ca18422bcc7410e86255a2bbc93f0c0227942ff4571929607342b84575928a1ccc4fd87308ae708f44a145718962128a2b5c537095d08e611c89428ad31ad434b45678ef60eea2adc945060a26cc1804305860a251226dc3e109b515661e483cf095e252a24fc49f1295153637b86cb0e410b2e1e18452858b0b2c16283b48a9724fc28e86210c1115261e3864b0b56168a2a3c8e9119d151631b863d0a1915062e0860e8a7f) (ReplayFast.packedGroup 6 0x25d649f8469026e0a344b1818092d7250410c813f1271259e2f285e3077525962f3844e92c705941da49618756028c1c8495f9142188c309495d84c2090a4adc5df0bba0eea4acc5090c46187c2e549538a3203d2211c3290152108a4a8c941043601fc107481f877e14d436f873a903b207440f83ba8d9b1b34457494f88c224ca4a6c4c909a221d24a4c249015e071c121487990f221ec1df493b8aba153a49cc941042625e410a4937859e02b448f4933889e266422b4835879620d2498c6b10d46167a497c033015a0584448492d854e0a22495c94b0992126c494c1e303c20ed2493c143112d249649f846f026e05fc4c98180924706940d483bc884702140388422924324fc128812903011bb63768460923f00d40b98890920315fc28f48cd8fde251a465c2e105c60ed23f3c823104a0eea356cce5199632b465b45fd928e1f8c10845eb9286175c352869a8a7b17f42f5869a895711841e184aa87c71f9c1f186ad0a7913e66918cff09f1232666d8cec918f32cc66648c59966331a460cc8d194522fe2168c76917b318463b47cb98c231f23b2c7650f9522ee5e18bd8901f2f0c5ef44ef89de2eb23ebcb9717591f4e5cb8bb289cb13945c4416d82da2d923e8cb4d16c91f360b68b5e8d832d345af46bf89ee233466e44f789ee232c66444f789ee232465a44f789d2231c65244e9897e1f4464744bf885a1f3463c442d885a12fc27484f7185510b62168c62897f1afc25f88c517e11afe32888c117b5194631b88bf178918de27788bd175d13be27788bb173113be27287d31715139616284ef16e90b160b684e516c105b626b816d169d00be007800d07820134162802e8bc30ee4407456f8c5606cc3eb456d878e2094326865089bf1afc2b74471920215b2191c4df0645109e2138adb08e21b0457944d7884e135c2f08adc896718dc25947c78f8e12ca48ecd491aad246e6a38d56923335246aa49119a8e3552487cd291a75242e6948d38921333dc27e490799aa33a2482ccd319d1240e66a8ce691f3334c67348f199563302477cc83193123b66428c9891d7321464d48e789e631b2214cbe5085123865f3842891bb2ee45e748d797762f4246acb911745002e0058b8091a7002c5bf442791a6109c55c48d3956a2b3226acda709a913d66d284d489db369c6d544e39b4a36aa052c0a516d112d60528b66801702940058b6a887f12d45a840a591a6138c27a84ed014a10fc58c48d3896a2d52468c4b516a513566d484d48b53366c2d444b39b1212ca417cd85105d18de6b086368f8f357c31b47c59aba1f1227ecd0509f913ee68184fa8ba734042e987c71a19174e2e98d18919b3314465ccb111933284463cc8b0fa331d43e6c42d18bd13ce61884f289e330bc27844eb985a13aa3e5cc2909d110b627b87cb0f9a309c2168c368f9b1f3462247cb8f96314a214cbf7085113665fa84d8898b2fcc262476597de12fa27bc8c509ee1f445f6876517f91f463e88c0a918b2f5c460cbc1117f2eac45ecb9511772e1c3e9cb7109df2d74272c16d1695135e578847082db1b040b684ef09ca2c4457784d682db05b459e46c195b2178655a8ac88503292414044ff948e0a0226ac4ff09aa17846da44d589aa36f227fc4ff0d8217846d946c189aa36ea31bc6371aea1b046b546378c6e35fa3e2c7c51ae61b046b447c58c6e35f227ec4fd0f8e344227ec5d31a3913ee27d87c71a1d13ee2e98d1a89f313e43e38d0a89f3174c68b44f389e613e42168c3e89f31f3462644f38f96316a278c4f109e610b461e44f38f9a312a278c7cb18b113ae27584f1085a30ea278c7cd189113ae3e58c5689d313a4275842d187113ae3e68c4689d31f2c62a4429885213a43b28c0489d31f4460944d989fa13643b28c0289b31f4460844c589f613143b28c00898b1f4460744bf89f212fc3b28bfe897f1f4460644b5896a13cc0528b1509d512d60b68b4088e311c427884e909b22c4a238c16d167d0a0626287c5050212fc23884b50fa522de6b683ff1add1b163d687a90de61432181c4b109760c0a076c0ed128104861e3816f02860482261ccd719b21e04261455380021c0c37186c48a9f0f142a9854e8dab251c3d986d48f3718743cd406d878a01c4036442b92861ad4215479f80021e7a45ac3c5013a020403648b19286245c21544e18096013402987371289095e1f1825709c1206605c81db04c605d4121464b878e192a3a9c3c5010a01b2211c3c508451b0e3a9894a8cd70f643da88188b9b00242e646598cb225122acc3c30ab1172600485c888e711cc49f443d800a10f2285c3c70a1514fe1e3853e8afb155c1e8866b0f7a15f22f8c5f101f1152641585488b7316e44a2459f8b3e250a04dc3d10135128e251894a8937126c4a544a5894a252a003c0070d851826304893e915f000436248ad87be22c21f0c3e112111bd600286f48e631cc44a248ab87c61382454c0d912791a6634c89428d2b1a544a147918f22251a3c6c78d128d14ee3ff853a851300041444565811224ec2b2478f8f1e251a2a1c0030a85226e1ec88188a7314e44a2473b8e762512399c73312891cd639a8944912f0f1c0904893878a01b2069c0d31279037606e893c81ab035449e40d781ae24f206dc0db127922461e0802e85870014161415d87a605720c4c189127d))) (q (ReplayFast.packedGroup 6 0x2a9e1b584da954b020c4494aa3813a027c1da4a8588720ef44448a849543338c6a88cf31a8613ec54fca631a692a7649f816515192a6e2c5858907752a6603a85fc952f03c44bd80f293c7189428446eb830e0174375486d85560aa443989e310d92a5604383569527011c2f8407580ea24f2546c93f08d22a32548c301060a0ffc1558868951f000c1b383bc951b00f40c04a8b8bae24fa544c03b01b5199e4a387e30ccd2a1e0438940950b000c1df42bb85761852367c9470d9e238c3314a838dca22ba46cc8e511b125ce3fd8658842725041098973041d29ee12881ee8d9b1bfc36646ab84d229ec4a040d38d56034c01d893c950309ac4a04a7f914e12ba53ec5d70ad129ee043820a94f3040449e4a77940e01540a883bc94eb25142698c9085231ca414882ed077d281e07f807d01ed1ace3598a0694e7252c0ef850483772db45b781b303760ef2538c3b30307021c1a84115830204540c1411783de045c0f94a6f820604144aa49838d6a260a26bca1d09ad29b62c185df14d714b44a94597928a229c2a085970ae90dd62f8837501b515a62c3856894d30f4c1df4a2f8fce1b32501c6d9146622ba4ebc94511421d0c4f248b7916e280a4dac8b713ae28bc64b8ca9192226d24d6c8b7135924264eb890889f328bc4eb84f88ba7275c2e948d1945a23423b2c9ab0ec910b651689ab050210b463e44eb935613aa328ca2d050219445ef44f1935613c2473c9ab11cd12d651684b4887f28b421f416d850228b40b640a5945a029225fca2d13560a0425f48bf850228b44d588be89df28b414084ee8c6f28b4140863689ef0a044d58a2d09ed13a61408a2d135613a465147cd850228b43e64a67850228b43288bd889cb28b414084e4858b28b414082c489af28b414084d6884f28b4140842691ab002c46a47c7916e1f1a259c8b709651f1645b87c4921f28bc487490b945e242a27dc9d709f513f64eb8cf909f929965178d2494c728bc69346d98db2251a265c4cb08f60ebc137844494c324f4080803901b905160a2889694bf0ed424782a706a101760c0805d030d11b6236894294bb05a40b3893e94b7251c1dd8a510d96084252cc17502ee0ed2336c673179519a63368669077d295e1d3838494ab24fc1258167030127de37189f694a71e344f7878e94a31dac3b683ba941b238c5064a4f814603da4efc93f0c12277c3014925927e00f41288924949b12140b9844c949724f41ca803501a929264a28531114e1cc2523c36106d22552522c941099e051c1064a439286098c050823e94830a0451682c5106e19ea4e3c44f138e1142187c25101a90c36186830f12a928fe3fd87dc92e301d410840db927a035c4b880da947b01cc10d81f6947704dc01e846f031528e64a184dd0d36160c2d04a3798e6251464a8c97146b203463d8c5d18c924766488c93101a317445e46c9916e3514364891d09661f14515c5a9105e173c5154a338dee1bec1dd4a29859e234e1ca859b8b360e22005ca2d11a628cc5ad8a311452002a519c4b5001528c64ff8b46945f347c1e78d20945b2c3409d8b0e85030a0449e49ab9356251a515cdad09a928a621f80a49347268c4a34a278b0a14ac4a94a25906e2d22511c93f0066118c510c1370301010e02180311121287e4a28501057214d2363c6c70db622ba50ecaed020e2baa2c0c5810b0a0eea50dc04d143300cc44842d18b561802133c2ed05a21e3211cc267047115de49f88950b6e15da2cbc6e3077512f630e85bf0c2112a631e8542894f12f425484a68b2b165c2ca8956942f059c50ac463089d284e16c8a11874e121a21ec6df0879283e08d83bc936b329c65e8ccf1369283640d887e939f273c3944317862e0ef2239c93f0c3a16c423989d10c11282e22d8954941318741df4a078c3e184a501cd45123a26b4364cd511aa6109469e8d3e89ff1b244574427958e109a140c4ff007e0a02500cc6518f518ee5b6863b16dd27fe5b681ad16dd226e66b836d19b11b16362889b12ad24d66988d3e8e271c4c2804293928e1b6449a829293fb12c425349fb87561c7607c81510a0d0ade66b871d19b10ac615b82b10f1d27e609b840c8567198c159821093ef1b2c45749f585b60b541da49f383b607741da41d383a2074c1da49f180f6026a4f2c9450e6a27d428049e196da18ac5b749d799f6233467e49ab98461b64612441f883e26aa2d2c6d71075168e2d285a2936b241c356890919e6242c27d89b4939f274439349cd80720ef24e5c5a307751b761df850d0dba1e9a4e4cccf19c5265e16c89969383013c49749b7928a14d41df86dd0e7526d64888d27135a34d44d9cd431aa126c61d68486935b1f1c3e285a9105e138c2e784f4935710744aa472597362ec2391c72313de1c9228fc5550a3d26a62988658934b14641dd45178a2e03d2148c72105221ca24d1c50d077e1b443c849a188c61bc24ccc5630a3d265e0b884850899264e23b845b08ad26364a084cf028e20823a7c0b904c603c23a5c74f0e96255a3c5c94711e61e2a4c5c6a50cc9262605480ad0769261e1ff8450930b0eec4b380f483c3078c0f088ca93071a942eb869e930324fc0c1898b031125fe327895b12a616824bec17502ee123a11ec94b099208f24bbc5e702ce131a34cc4c713ce1a624bac93f08d204dc4ba816b0301) (q (ReplayFast.packedGroup 6 0x224224ec94b094a269c24e4b578256225a5aac1370962101a084c25f02122b625a9c13d112d174605a838489d30eac2e844bf8cda2bc455884bf11821b842744a2b8d7212cc5154b518ce62e9a407c64313151486290851688df203c262418188de06021d8c3b108892d3e36b8b148247048c44b4b4d92961d9c5694b4b899e2502370cc71137631ca35cc6e1128108b65db86b8845308a44a0422b845a08ac1de49278256249a336cb83039e2e12250c94117522ed433641cf839e250224dc94b064e1324207c94b0942126a205c40f131e102a5a2c5c312712d0e39c88149683017c1de4a398d6a28e2322c4c90c892cfe54285a0967b20d42274b3b953e350a381c7030e0a0eea4b1c16b12c52ce645d8764861b0b24186895508ee0c1a59bc3bd062200ec1754b358a5e1402599c13d077925e636f850086b30d644bc835a844f2ef41138bbe96632e4c3398b9b146d2cbe09b8b2a965b0f2425889f89657094451e4b29875a028c1c44b2781460e32592cab115ae28741624b238792253a590c12f02412c7e39c82149567135c558cab101622aca58ecb9d1762274258dc531100e1cf258cc5d318fd27e623189f893fb028c1c549c5876a02141a8464587920c9c4fe44a1938a1282321c6430c8a0eea4dfc3c9137d2c5e4a38389070a1fbc1958662962b251c3f186628bb31c042ec4b1382de05cc28743a187422c461c9838894d30d9c3dd8a68961f24fc01c805702fd060e267818294e30aa42678a70961b13145e38bdc96072c0c1de44fb947613ec51689ab05021afc67844c5947613123b2ca3b0ec9136651d84d891c328ec4704429947610a225fca3b097d22fe51d88be89d328ec2744b099612251a585c94700ea2c26474821088cf119c0ed894094d329a41de4b07853a0a22582c0b70096224237ec0870df90826231845284030824100881496070d6c03583509603252c474876110fd1f0e16c84850c91151e64087c2865f252c3b3854683b3252c48b877310e9020e0ec832f010601b257fc80319852b062948ac095fb16fc31386168c832db43208b6e857314c435a82b893a319cc5e344698bae11a44b246199a9635344458a5281c3321c64480e1062d182630c861700a60ffc17e46078c1227443034afb9486250257cc27504f6268a57bc6a30d52255a57ac5290c42184a4c1c9170c8e260a4f8c47d083525be10c81f48c9701cc4f8446988d224fa10ec8250c95085e10e821712a9019e03d80668abf157c2a7427f928a0c1c4b7827e8e9b321c3a68c8895e7021c1d5835094772fac12a8be8814b28ec052899d16c502960528b7a933b2db45b7899d16b52bc664f832b1939294e6a58a531a99272e3f389ca87af29744b28942848f091c05c816710e105160e483d702892bbe4cf81ec95db24fc01f825103112bae3808516835705ac28d40798afe160c1dd406f8356069c4aa406580de01e4032809a95d30eac02a4ae796921f4449f8b7716f227fc572cb5b0d812b8e4328d3c8c17250c057824b0ae7250c3058572915f1b2c07488ae95c3022c11dccdf19c2200c66188c4814f250c12480a704752b7e49f861d0b66181a56ec02507692ae64a18249015e08ea548c0af145126fe4a584b1137d235e46b8ba9176929963f187670fb9298e0088017091e0a941d38350921f245c11d490b990e1d6464442d1943224fc1e08891077600fc16847f9891e0eac0a887f89213242448744fd89fa243a275c4fd1215131626284ea896b12d45bd4a3b814a2df2487ca63121d28be5318d3689e713ec66d8cf089e313c44d584f318dd289e2788c6a8ba713c463444fb8ba6299205eccf509f502ee05d80bc903f251c15b86310c5a130a12ac2551279156e2ad8a9087eb207c4a243f187e20fd455c4a1b84b228ba4aec249015e05c44ae45d98bb2289a4fbc2511475146e04f8a1a861f24f428c851b061e24fa37bc6f713ed2b6e1d382c707192836506894a95531b2c4a3498b9316250a498c6450aaa240248fc9311285233e4a588e31036233a169c2d3123d253e167894e82c3012c0b04a858a322aa2529c43b15091d4e52989468d33077405d83290ea5157634c89428aa319142ae855112011f4646887d095b301ec07b4ad591fa1a72569c8e90d2d0f561ea83d70769224e3238692816702cc4494ad187b60a22567c8e312952b3609b893e959711842274ac999e613ea562c5310c1d02f605e83b495871d844a54ac18c42185255fc04d01f102c6058893c92db03dc4b680f8957b24244854161813e058450c431b86360c744aa41f3858a139433d89ff16b5019e07b896f01f50196032806703e5023666f808b94ca33bc2e9407980f202340f9406f80de022c0f94a098c4228224f8c021003e006439c89f0863b321c18e8c8886373224643831b1577134c4a249bb990e26ec644431d8e8e0c744a248c9919213e2374c7010dd126fe4a5849d137e128a39ac945100214c439a46fd84c603da16ec2dd0dfa251255cc0ab00ef07bc03b81f4946f2ec45e344d7927a2b1c26b47c38f8628da55bc0390352062a4f8c50713e11ce610c8738956b16fc453861113d21852557c943122e0eec2d08589098d282e22f8a0a955b23f43614aab87aa24b2554c5d90a29119e4a084cf08cd15a62b489428ca7352c6a684310ca519a65de8669177d) (ReplayFast.packedGroup 6 0x20760b28af08d9b207436683ba90d705945b444f591fa21ca271c4e309e918a62df886a8c4f189c3148956984b109c3604c2398fe308664a8b64983f00f41ca80d4983b231c57040ef9282307439c80ef077930760bc8c1b853e0d4a5f9ccd119c51b2646388c519be13cc05e86c897c70eac4b6c08712d92eb605a883897471f2c5f88b6709a631cc45e4b518b12305a31bcb930c6e2ce45a88a66883f042420f49d98fc62c544ec879096bf008403d80ec91c32fcc5b642bf96da0afc5b748af8dfe099445744f191c213c2214c42909e1239e47088e68b5310a447344ed8b5213b2271c5a909c523c65af88f096f32d7c65e4b6596be32ea25ac4b516c902960528b6489b32f8c26c4b6196f22d82268c4d112810c3618689448b031be42c04609892618224f5c9eb1285036612a80d8924f249c4a342118422251a57ccbad128d19160e68644943709f457c49838b0e260a501c25904ca280a4aec241143502760e3895c805f027c0174083813a020a536c6fb14d92c7658e894091772e8c4a3476591761d9260cc433086a141a5cac0f10e9e2e5260bc7e3147d30565378a4e952704045494afd8d5e2bf2609c26901e1304603888b4981f014c08385f0916f22dc6a64be5810203c2533ca670ec928ae5f28d4a910322046a648ff957a338c515487791fe21da606c32713f9302e1348263098d30265e3846e963b2ea458e46518b861aaa262c651098926ce05c8870901324444d946bd8d7a202233dc67b0fa522ee27786731175301e295860e830b061c4b4818495cf2b9c5b0457d8afa15e25b3cc9316cd1b266988a2f0d9130161348a4e86a3021c5cb805306a1249e2ab87c10ea50d464a2835114ee0aac1e985350a0108ce11984c682bf057c4934c0389e634c2600c8e912952ffe1e980e097ef2fdc3b24bfd9a9635342ff843b08721e82593c3ab164d2a561d58a94881f09ac07841df9296077c2074bfb810e09ac54b49d193a225024fec3ab13f92fe65178d4297ef2f7445d4a7596ce26ec53a4bf598f62fc22c0c8010b0229921b5ccd719b20d8e1b1836b12a926b64a28c7109a626b20c0c93f007a06025f0cbe109b129a61b68a6896ef2ddc5b049c5891e27125f9c56f16dd2fc66488b6697df0ef403981ec97db09ac25648d3858e234a26bc43f014a2d945d0822d173a135c5f5c6c10cf50c2e65b8cca85870c2c1614be9933e08325f3c9410392050c4104be5975e3532552c0b515491e1664a88f916be2af465d8911199e1e125efc67b17392b1635a8ac497bb19ec3eb40ef81de083a485cc871912242c3aa895697b7022c5ecccdf17af335c66c889b14d12f466338c7a94d31f045344bcf99962f366488b67196d07f60fe81ff06a1247648e8b668423238c1084aa1928a0a7c1858304936b2db45b781bb07a20afa4d6cc7b13691e1655089ac86b7332c046435786b60d5c14f8784978b2f742624bc38cf62e745d84a2b9592244454f8d431aa21f145154bc1810e20e25ddc4b912a92ee61528288976f13ac5d9c0bd12222a7c4d9c9b313592ebe21c843b077908e64a180b904711bd636886f4975b1b5c47182b28d5709a43558941133e021c1064bab814628a25d2c5290c252e8e65c8ccb195a08ea5ccc07d12d90b4e025809f05a500d62bf893a805f00d40174b918be22e4454b4b97810e2a5a5cac269098d2e460df8a6e971f00d44484aeb8142092443845238a462baa4f5c07913d52e361dd8b8b8ac624c24f5c6b508da27ac26e48c192760eea45fc8bf097e23045c4c80d18b922ae1cb88aa970f0e5c4aa4b85917a23025c1c6cb15052dae34087b90de92c463d78752873f0e7c5884893929623a444945118a222daa5c0c5070be108a65de8229177d21de35b887685030a0427b8cc3100623225bfc96b0f0d2df647a869c912f071c4a0474b825e225a36dcc870e96322227fc6db09fd2dee193839512c11416193850496e32d6c3e68b7081eb14bc07a4b7591360ef45b9ccd706ce33625b8c67b144a07ca48ecc73128a319c63d891c9013202443b4b6b8a661f72547ccd719b2226c54782b6824704f409142118dae0842315c62b156918ce26884c90d850afe3158633077d0aee15f82ba96d304a40a2422b977a08ac5df4af18252225a558c3d1077d295e0a0815c947704dc27d4a2d891e0e124d3c32b0ece295a158c2e705620efa018c031134d275645f88c09357335c1b18cd8916f22044438956905f0bbc166886e8d7f251428089d50e7519b634086f48b9f20bc2e744fb8976238c20344d79562135a0f9c66d156207ca27ccaf10cda2ac427d428195e22ac43368a3b09f226ac1408a2d0d7e33b235cc6b9116d1b2635c86c8936b2bc435c89b4948319b45588a40935b1ae44d648c195e22302216c66d156228ec2164651956219b432848f195e223c22edcaf10bb505b6558816c917f2ac433688be89df2ac433684ee8c6f2ac4336863689ef2bc43368ab1147613da3e6cab10f99299e558866d14cd1396558866d09c90b1655882c4884f2ac4213467b8cda19ea46ac66d11a9002e336800b17222e922d4c6b90b51173e35c85ce96cf2bc46534b658cda2e3a5b0c66d17192d7e5788ca896bb014c2f849b7897612c43494527928a201c29389b68a5b2514403852d0e612d6612f895490e71b9c43949a78082)))) (q (q (ReplayFast.packedGroup 6 0x2c0e211886b11950516211814511951ac6358859e835324fc0d4803913010abe15682af0ea529ee1d5848f090d26b66388a271359299e21188fe949b2f845e98aeb1281290e07f8b9894472ea453348b7916e352a207c8070ac21e9a040c081081d06160c2893e94430f3c1e4887e93bf01c419b49b9876a232c582493995ae28743e649378afe157247fc835190d228662e8c4085ff251417f89b906090e661cc893c837706ec41b893e8eff250409f88208e8f13444a0808702a107664a588fd03b118fe510893e8c7b24fc1288a228c6f1d0c450850087f30fe45c646038ece0eac1c545d1928609240e38a428a8f2b1c49e8ad7143a18da25cc0b1015e167a24fca5915d5114e28e89de80930b640244435912a310a18fc94b11c60c7a219c07101b90fbe2d0894c87db1be460b43e7896e136a024c93d0092250421183cb18c2270c24284508093250402482930846318a1d8c7550c790e1e2de80648673117c12984b8866f04dc53d43238186031c09a81ec864301d43c8431f8fce1a4a18cc94b0a6e1d1a18bc3370ece127a184c12f03e106de18f8316836b10d40db81b50866141c64683bc85ab0a8420d409f813e224214bc5a10d250a4e19282d4842b24f41288c1e835f176c47c41a38e720c6410b415583560ed2079c6a918ed02d64c48386812f282430d40939566317a028c77f0f06273a027c7ad0c05012616c8485009e0ecc0288155009205241d98051090a2504043826b17da03cc5f280b50126025c10a81a300be1ce20aec94b0c8e245c197404f927a01241f683eb079a0ec41d389410ce62ea40a483cf18b636044a58485013a108c641898917a620d46308c5d009e24bc021889102aa2d1c39c843f014a002c46e85a908a6065c5c981f1173e073c5da8775179623f45f08cc30ba603445598c5f16622f140ae85870d6a15720aec485074e055462e83cd029226241f78d2d07ce352c1e18d3d07da33ac1c68cad05260a5c6ac83230a8e335c4d58bd716ea0cec19c8745027e057418481af0641114e3b3876d0ed60cac4ad838d18ae03460688c8a876301240a48c5b1296245c1e687c302e6123c2e84199899a0ec20cbc94b0c8e06364748c5080cb1ce403283bc8093250402489b11279012662d894b031a012449e8c5b18aa252a024c8ff127a250462d894b031a191c59081cf074e121421181990092013c1da828b0e7218fc0cb4199964212140aa82fd023e262463083b508a6010c1fd83f7033118fe1fd83f703e1066639c81f0832f114c0cc8197127106362428c691282063404e893c831b2504590893d084606341468936831b250462d8a4d190a313449e8255090a2fbc22b894b18a223a421184bb074e0fcc1fd863f0fc6252c581818d0e8d2fbe49e8941084631b23a3c8fd0ee918fe1fd83f30fc6108c1d3894d031b121431f874718c601240c6819705161ce40ae8bee964307245904b038e8e318c3e18049031a065c08f813905161ce40ae8b0298db31b45084c8d80e6026a645c0cd03d9321e1da875b1641321662d894b18aa24f2641c423126f24dc1da4a4d98b6252c2428917149a11340b7848f142224f263ec26b1281044e39c8113042d11660b8845898ef1fb463b46038f52143428e860295a7252c3238ad298f3022c5e78cde91ff29b462985a08a8f31942a38c8116ca23ac66788f1120e23fa556c94b0ec22ab263bc90d11be220a14ac701052931d606581168413058c1044b8d87c2255a281c503171931860b98c608e8f1b64242845718c6119408f874685cb0b9417480da8c7318e41f24c6f94622dda4d8c05104d631aa3accd590f8918f63ac89568c0718f4301474785fa0c2437c87470e511a5616c89b080cb01cc032449f839a132424f433986720cec17e46438d4a190c34a4a37973628dc5e24c6d8272318a62fc7d1106e2dda0aac14f02aa0c22033c0ff00cd16f610c8c5e8b4716f42d14c6b87662e5a634c1690899318e2428a4d18c21132440c8811a952f960b9816f076a02d45f245d1875a1742630c16f0769317e09a81f0926f013c49b4c5b8c8a250262cc3a70721315e32386a5189931563b3832b1421314e41486f698a31a5c502869295b303fc56c4c4f814609ac04383ab14ed313634a89db0d352f1e5e384d89847174c61149ad98fe330c4d6407780ee0ef206bc03d072a035a455cccb18ce22aa625c94b122e2d32624c93d158e2c92623cc9511e1311665688c4935b251462e84d318ca325447889ac98871b5c390487390e625125dcc93f04a22a3216ac2d5177131064a28c7109a62e125bdc2cf16f530fe1c983a3071530f606480f8985701c46154a55927e118c09b8a5498770adc66f4c39928a31cc4068bf4986f143431883e498071ae44628c02944309445104c358756028c1c54b3d94520b3c05480ad167930ce17083cb089d22ae63d8bcc88d30b3c23444ed921a1a9c34d44b9897222aa26ac4ed09a901f603e80f89863245c33748738a6a21ca393c2dd089d0a0e14187269353251440389a8985f25143738807149113165d484c4985b0aac3738af29623155c588429185660a443314c2b85c22a94465466f8b0e19ba614ccdf01792f665ec80bc824304a40904c078d6a301a305c94302ce182a613ca2718fd2ffe67080bc96d32ffc3a648b583c622d2439c5290a01) (q (ReplayFast.packedGroup 6 0x97c60a492992ba34b2118c0b104a22a2c118466592861ad43324505929624a42824b57976a2f2a5a9c94518e2134c5fa463596da2dbc317863512ad025e2eb809696a3014c18247e591c6251a31dc6410c751f7e3f287df0b7521ee43d85bf0b8d280e26884c910f925be282894a8ed3252c32681d888df13bc339846e8cd304d44b740eb81d6062a0c0c93f026e0602113c2270ed219a2371c8290dc6280a31cc4bb0962327a251c4d111fa128a2a2c5450c712c1e1458b06969f1ad42dd8616824f049c5a94b4d87fe1132300c5b70c012c8659c822916410b2e23082ca96831d9c46749fd851a0f72256c2b30cc61ee41df42a18d6a09a4256894084ff0084011894505920c44150847d04fd16be49e88950dae1d9c4fe83990656284c1ca89450b5e14642a48a5093fb1d9c19589fd127910d628c8434964319a44a08003044e0ef2588c4bb0962251c3b38c9e8bbf081437485de8c430b742ef45258a4a18842844629911618a2558c11b168118ee31d8ab103750ebe1d78a6e95f730645374ad58a6e076218fc94b0ed60c7a0b0c2e302c111e623c848312a92aa61da883516ad06960d28133031523964a0808711c9254e4a58767063d211e4238d3c8f1b1e3403a80d49147028c06d420b97d2082a24cc1cf0931225e451893d1286225c1248afa8933126443a48a38e0a245c2c58c17128d177e2ef89528c0324fc4ad8600887b14d421e83be901714c4453854084630954118859e8b93228c2e448019002307a1abc3a706ad172640585c887530ea42224a4b927e04cc0d281849483252c5288892941f0aac414844a93cf325464849d995662dc20f9ca4103e624fa4e0c2a9070526e64a3827104ee14343b0878c933719cc4a0430389620c0c4a54973877614ac4c2494d87720be42ba492b80a614c413180f0924325cc4a244b5896a2db4052843f16922d1c4cd8b6e809f013c49f48af8ec62d4244cca4b127913962728b9890ef31844dc487389ca320a434c27310e520763fd8c9a8e8f23f43a346378c6e2512301c32b0c051ffe62b894287db1d741f640d781ae24f23f8cb11128d13b627689428efb229443b475f8ebe2e0a39acb4f128d17a62f4894a8e3b178c64240f3913203ca32ec3cd16410b6e16d89c08b0331344a145538ed6314a16fc1cb182106ae16f81aa895f1d8c5c5444b848222ba221cad512950fbe00e801903750e0e267835286ff09ac652437d922e159c1f7432d89a213245a642c1899a13040374121927a0b840908423093d07d64ec894682430b8c170837f0242252c49583db084624f2090cca912860b644a28121105220ac0fa877d0ace259c28a8a85089624f20facca91286048441482c105b20b8c170837d07060b740fa42f5881a283c0c341f59286245c4288255103628144158829079e2514453875b0c8a1a5c196865d128e236c2c08a650fe21ffc04381f50bae1a8c2dd8af7172a15e44478637107e22b20fac087097624fc231813713f228ec0fa81590e720174574826912ed0b0632782c082430b644a281210ef62aa42a9412182421d9c4a34121824224f2160c96705b225142d08515150a112c49e412185b225144538ca91286245c17182e106fa0dfc1c182dd088624842d08851129a32ac1e288cb0e6a279c4f4893f0a7632bc3ad8b03024220742e1813d10de12bc43482f50e3a1d043a182c1065a314432242c192ae0b043a386110a0e014c29885f08e6b32ac1e288cb048a250c48b89210b42253416c8945114e0df41bf8383155e10ac1348b97010e329c02985750ff629dc09e86aa8e3b1cd42808053010e1c72657c2ab0dce2bca655c92107760f1c21188ca92430b644a28ca91286179428a8a85089724fc01f82e10846232c4b1892108c5110e221844b05b2251465489431956179428a8a85007e18fa655c2e319560f1441a4cab87760f1c21188ca99530b644a287d51952314c4a34ca9928624f454d83c70846232a653c6e307de30b2299c9450af214cc29c4b9580a614bc2d08b94982f1d7460b4059860e016417e4ca5810e2ba2226c44d132a115a189c3131159190e3218942994708ec05e4b7196e22faa14bc297129532862e08614993f31444a54a399472250a64ec7450a85326e1dc80a3071532660b1893e941f01745074c9585b22512649c9f310a90896283822514dd2c7e0e786470ea22502525c98914960ed2472cb1f128121fe32388e510fd2c164718b0495a32b441da41df92960c9c0ef4c91928a0e9c2444733859a0bb43994c8f8b5a14fa645cb77106e2b9a643c1670bce250a1ebc3d7089d2fae5ad893f168e20dc5f54b1b914e2c6a1a0c34119ad0e9608283a501ed02664a08739077a07c404c8212990b193428545eb9286191c2f54c8397322f1263bcce10115236632388d898db0ef418882a104fd0c5618a8216822f01d408b4c6980a61cc2631c5370776159c2a9415585ae055203ec0ff00f90826242820898bf0f7c4ab4c5b9286259c2154c438d5e1adc1f2406584a21ce4032813103e10f7609b83dc983f1be453243178ece0c5c4a54bef80a614c42444bed927e118c09b892302c606125f2c0ab14af0ef439c8a5697332acc4688b6316ee2c7252fc4cf084621ac52f4b8d8656028c1ca86029663058c2318c32960b252c48b87670d2511ce49f85d708e5) (ReplayFast.packedGroup 6 0x121422c406d8172117c22d8085074e0b640368a8b04c607e4220897d09ca06640bd8947134e191410b893d047f071c124823f018a2054422819683f3098c4a4893c83bf34f4404406d927a092403689b2810b252c26481de80db270c4cb83a705b211044be84e514e60e6439481f912fa02140ee806d127907e652c82a505262c1c4a380590db20fec1fb89a7127a071c39c824903e22c2c0fc472988c624fc1d382d912fa0e142728399138629cc52e8531114e1acc3cd8c3708c21be4453846513860b6414989470db2269c39482910e861d0446f88db0b96306261bca59084624f260cc5cd12ad301e0a0841a808705dc0214777927e118c3bb4abf88460ed205bc0b7157d10ce49e824908652fee4658a16977712dc5dd4b618786102a522c329064a318424282d90c9126364a08087131a267c5224233839e09a411947d18fa22ddc5b0899d0d812fae59c81bb17b92f2633d8b0d15ce19cc39e47f396ee28c41ea47e18fe61f843ee47d797ba28c43eb4bc584d6021c05180fc8b4b22542d24ba78f5a189c61b4ba18bca301a300c93f112a180216bc2a907660b5a18acbe1183d068e18a81a2973f20c4504476f91e6128216bc94505ae1dbc1da48d98d822f721dbc3b71831180628c86008e7b2e9c5ee4677914e1b9c39e465592aa085c32a42c3851e0b0a1b8c941175219cc1b7cbb1178d0d5612481c70d4a19dc31c8386867b244c1b78355067a0dc42e588d8862f1d9c4a584b1062d0f561ea8b7716c226746124b9d997a2d8c5b08b99172b2d246124b7991a22f7c41b8b488c8323543204b658fa623cc46b84a1198105b665e816c9683325c5b24a27992e2de2478cc9711e123ae51388ea963b289c64045d38ba623aa582c5d319012b9e5e48bc4896b12d45cf4ab3896a2e82005c4b5001502960528b9e91e702945d047d3814a002a0f9c1f30fa51f5e0f987d691a307cc5ce47d195661f42213cab311a10f5621387d083af225447941c18382075a00ac01507a913964be8c5888df13942374a7f879e29fa56acad5129512b62568946901f203c4a1497380f225ca262c4e5098922be37c88ae8d3f175c35786a30d3d2276415889c847f08fc4a14aa5960a252a4dfc9bf12950c7e12c831e8bbf08842ef4a8d9682252a43fc87f129521a613888688abf1d8c2af447b87fe11ea526c329154912661e78498929b0ffc4a64a3f8df21f8c074866e89b32f4c55988d1014a32c464584d891e716dc43c86d711e620ea449c6f9147d136665984d88c0324fc3528600844f2d8c1138b768ddb0eac5fd41eb83d6250c37685d7156623440528bd3158e29340f58943122e224a526c7ff196232d464584d89127028c51446ed8dda2acc57346ed969210fc05281eb17a632cc2148a8d17c1190646b8b9482bb05744a344d988522a345f041eb9522224c0f58171059e1bb20f5c1eb09b22d6c25a81eb02ce33144c18ad7084e23445cc8cb31742128452684f089b32d6c25a8b47087e2e646598cc513062b5c2138beb0c8213c458e84d8998b17444a04cc197c210a25cacb950851224e6608a91128e245c5c68b7b112533062e88940951b2e8425041eb927e092c01e80a1072a059c54681eb01a932fe4a08ba90ce6237265ec42711a132ee19289608c832e845ce822c845325045d4867316ad089e11483ef0c82089a65acba91282002c33988dc9967002c5d088d699632b5c50e816c81bf141c06f4c99897612c42f4480b809232622f1c5e30d6a202a23cc4a708f1181e303893e8ad70ffc23f856a94ff0f0c2ac82bd857a13d244ec5c114fd1cee4a2857912ae227439d456d8b8215b21bcc6af06f132be1ca82cf071132ae4538af509160efa63ac507018a31d25a6cb4d0a81276e4ed857f00f2259c405411d823a07c223cc47914161152222c48308892aa664882f48477231c11d45f992c62aa2022c0450bf132a62a983ba994f0a7c0ab8352993725043224c95864e313a648c159080d321613482610ab930e6010801904921ce403981c710292d9e2c389171001277605c80b10b3d139e34d89dd09cd29d6231816308a91ca623284610e51228e451893c917b30e453a8bf0894b252c19384a48f0f179c22a4505802e003c009894b07b614121cecbf116ce1b8445e439b839e09a43c34215927a01c410a4379873a0e6c1bc83710c3e2bdc00343f5928a14d429c88a70a520fd2552c01500262a923a8c2510ea1320e41a89a09897252c0ae8a05189531fe29b894a98af0b7416c8c2e98a702c405c84c698a30eac07b421f843e2502626ccd70f6e3362618c94b0ec22b4a60fcc73128a23ac4778b890ba530661378444982f040401c80de9823074c0364bf5823e2bca163c395058e2ca25f4c3ab064a0e123c7c9470f121e3c36c8a3a9797193c4804bb59286168462d4b9996b620dc5b84b9589422f825c5c7af081d11ee02982fb0ae911d623a847b12a90f5623f83d5054e106a4ecc9d90fad23b63f18af8892b0f3c26884950bd1236640d88d891d723ac47686e118fd2c6e3738b1a8d832acc36047858ba623bc63f85db0f0906b60d6861a93a327445e24b839196121a572c42715c92dc65b18b76968b2d142bd4a7d94fa250a3c6c9470cc61fbc3c6474980ea1d221f3c6f91861075e0eb821707cd08fe0e38249047d2a2e1d586fc92bb))) (q (q (ReplayFast.packedGroup 6 0x19a418881b700a102f64a58553128900260bb893d00520f040b48009128e250c4a5891708562a9418f8825155e09a44a083ab172d002605e8009128902f64a383c1005605ac49f817702e605a40048c71195a2d1c01483ab1ab2252c4a18917085602f456a824504b225045578087182502f64a1894b122e10ac49e845902021d9c64f88db114e2f4c3528b93087e2e645cd883716b62b1c3608bc911e612845f0854718ce2c7463d8b411a5a19044758085143a2b5c35186a91b02330c5438ccf01e2241c134853b15ea1b6c5eb8bf119c625045d48cb709d619cc4ea86c8801332b44a38d2d02b605dc5e9816b168e10fc49f8173173223cc4a186a5172612845f08641173620dc5ad8ac70d822f24475894b122e05a4215854718ce2c74042893d005600a40168011001e00340df8c73123a129c63d8cb7144e33446ac81df08ae118422d83b318ba2d1c5ad894317a624fc41b86a5172624f4563894b122e10ac2a3843f17322e6c3608bc911e612845f08c67163a19044758085128e1d9c64f88db0d461aa422c82d701fe0404515810318ce31cc63d891d144e32b465b8cd1128e34b42538d811a7a202454f84850012242c5c281f9118e339405e41df995a32dc6968a1d15ae36041e181911a7a330c4a08ba9076601f43568673152622fc51581f9176506fe0b48173005600a40bb8943037e0a840b5893f114e2bd44a5891717a61a945c98b47087e2e645cd883716b62b1c3608bc911e612845f0842b0a8e319c58e8cad137630846618ccf127a0ecc03e89471a5a19044758085143a2b5c6c0848b08b20adc08089411752338c51584e50ce610b45f88cb71996337c05e8a9f03be24f450e8ad7158e1a945c98d8118ba12fc6ac8c0283bf356425581de837f05dc4a189470782117a0c8c3cf03b1056e0bb8bd302d62d1c21f893f02e62e6447989430d4a2e4c2508be10c822e6c41b8b5b0d822f24475894b122e05a4215854718ce2c74042893d005600a4013802d07820ffc22384411ab2251c656815b1296251c3b38943122e233a0adcd2d02b6064425389bb05f2308422c810108be13920c8c9431296245c215819108fa34f424084771a5a252c1ff8bd3087e2e6447989430d4a2e4c2508be1173620dc5ad8ac70d822f2448b842b0a8e319c58e893d143a2b5c6c0810101fe040c5158809153e06fc4068c21090a117c66182a1199e2bd44a08bd70ce6338c5d480bd085a337c45e830a837f2f4c21f8b9911e6250c3528b9309422f845cd883716b62b1c3608bc91296245c215854718ce2c7449e8a1d15ae31745d187cb196e289c66881bf08be330c15086ad19962bd45ec41bf98e611ca0c8c3b308b1056e6968cad128e35641ff843f173223cc3528b9309422f843208b9b106e2d6c3608bc911d6151c6338b1d010a24f46c0894518e231ec5a084ff129624f41ca89470ece24f448b80db02b6141c31c8257127a04d4206819115f606f40df843289ff31744508ba3197207e44638cd119ca241c05e84eb153e1ae4698845f19862a1c1d588c501f203c4279810104d22bd45eb44e599860a846678af5120e2f5c67184ea894f319c639891d18f632dc5138cd1120e13ac6718ce50923200c6618cca890b250c4a589170856287456b8bd318e6247465b8cd108e711cc401894119c619cc05e8ba9117e07e2239ccb719861ab466580bd06720dac66f445f9296245c4578ad488b317c44a0415b851e102c0ad82ea88672a1c07843fb8026003c0b28c8287d324fc2318a4a85af251423e82d687233194582435582c62ada12dc93d143a2b1c56b8bd3127e20dc5a38ba90ec905ee08d817b077908fe231816b138d08ee49f86a508e508de1cc8388846b319c3e5422f88c62d52112c9430c8e262a0fcc23b128d06664a288a71669063e4c48a2882d305a4643893e82f72ac402b80f882bb0b6423e845681c3038455d4085988e021447840d58fa22e645a440cf96b62e7205dc63b17b9029e6108b41010b1b8463d406d875a2a4a030c4d11931015604380548087010c123893e808724f42e8806d00860b6405c806109ca1bc2030c93d00c2098c043819901722a2c042894705b2269c0368043074e0e5c06280cb0d32206424783b5160e115c227848108ee08dc60a8225094e08fa030c06d00861bc449e8393072e01b4021817b0bae1ad42928399010a251c16c80b9134e0e9c4be822f046a08dc1c28845130617645b384570c8a108c1ff848108ee2964245821700020a941498b07102a08fc5a285a10db201d402984910f120bfc1aa850d00c20d6413c836280870e9c16c83cb079a02ec067869914b220d4021804d03f22244064893c808702141e583cd0176251c16c89a70722033c34c8a59106a010c2cd83a7127a01b422884810792071c19c89490492029c12d88a9121e03540ae819716ce00940c78b43053e0bfa121c6e909fe0eea067c0cf049224f2067c3cb079a02ec16c80cf09ca071c42a40cf838e098c067415d87960f3405d857307920f3c03682d902ba30e4228842308ee20d432a8955042e010c09a898f07d2130426d83650779033e1e583cd01760fec49e80cf019a090c2198a5887f7031449e439187960f3405d8199074e0b642478391151620d434c80c5127907e60438263009a03f20ccc3a7010e01343a7417b85b2) (ReplayFast.packedGroup 6 0x25140f084af128202d43238a6d0a6e191413c40b5802a251c02489450dce1a940f084af1282252c1e48b23093a25bc282844703c6121c499834f08ca0fdc1448ad1016a229c4c48c610fde05cc0298891007e15344ad82d083c3028c1a481e112820ca40658bc111fd0d2600a834903c3190c0f08015129623f44a38c3101460eac422404f927e013c2d885450c0d190e4a082e305c2299a0f0c3270146250461f83ab03c225b2300c44109c5177e48d84e5084a34f226ccd3109b1173e638894509a623ba0b7cc5d02dd15c623c8d5109c61f1422044f989ee338427c44f399be13ca274ca2f1231139e5178d4489cb2a7c48c44d9953e3512259ccd119c912a66678904894f333c672449b91aa237223fc7d311ad002e00588d688f336043e344459b0212ca220cd810b9d0fce48b894a811f25ec047407b80ce01ea0e2c7a9174d07060e281c0808b1334022419b8336250a1f4c0110e510ede272894683230f240c843a9840a18021b7c4e71285082e1058940863f13341db41f3834e07ca12ec241063d093e2c585de84470dbc31d41a78fa2234203dcad900f60ee4634410f834e093c12e810f04450cb61d58bc485832e540ad416d82da2dda142c879094e0efa136c5db120509861cc83950869067662e849a83371a843584173928a201c2ba416f98ca2d4c65b415f911a22b20a3ca9b0c85032e1708be8802b00544a0826102e2252449e408f87560e1461a82e10196324a022c26d0751005602283c31282051c267847f127a057c0b78173091e023c22b801514cd057e23f864905c20b8c5334015802a0fcc555408f82e6250449e82e114cd01164a38571008a023c02489450aa6057c2a4807882bf15c4022808f0d4a191c3324107801632fa047c93f128224f4598893f02c618f45334045927a057c5d5857102be24f405189471282021c1358c51074a1bb404781e1008a34b440d85af10fe13440ce820a808b2b5c49e8571011e2504043826b02be028c62881070756251c4d8894505821fcc1d281e11b0201145218a2b1ab203cc2698c5d195a1bb40298ceb18e232f469e8bd31986066c489828508810b0656b8cbd158e32c2142c781189a2f5c28e87450951066e49e85711282057c043826b014631441d289b1128a0eac4a381e11b0201145218a2b1ab2134c47486ed19d631c456b8cbd143a34f43238bd30d5a30d406580c9158e136465888ef0fe62ea43b78be1135a0a144ce819b0342056c6248b4708c629d40d283cf140629da0f0c0a30756040c1358c0d064e13a41e48445072e03140f082e1116a318423c415f8ae2191c4a38c4b1935023e49f8463127a058c1f48941128e0cb4376816105820ca4247883502be023c22a819303090b06135808701460e94628893f02c60fa461a8c4f072e032c06482c113010cb64a0893d0ae2245c3238c4b065a32523bdcc5d128a31c42698c228ec72b1c49c474f911e22b22b8c941129613241e48570817702ec59c449b98ca2d4a223c94b03c2126a219cc7d13190a162138b63050a1f342238432812f16fc04b4445899a1112369c6d312891b1e3c08c4d0d8d1ca604383ab1759022e61d808a8db72c8445046d38a6a25e41df46c9872a2c9a363c627103d1ae666b8cd90cce19d4534463b98e22514613863a8d5b0c9c19581968d37319c63d88bc8d33134c4ea421f977e087c5de467b80460084070467584e209cc3a6466984f609f43a646678032006c0704655928e1434272463b89a630822b5c47f078629d2142cc6f0fa10a0e14282828ad3228446244ff85ba2132272c5550ec61d4a13cc94b11fa2c02121c80b0f8503a607482428447088c13c44a78da620ea242c67b01e111ce1ce8cb688bf2d8c3f942bd94ea229c29b82bd0ad5114e323894a82b72ea40ad8940888f23445188bde88831dbc5b28be10f090dc65ef837088672ec4078437597e2289a1b7cc2703bd029e63280a682b72f7c0ad430b97be19ea17ecb9b06dd0be64fa8a10814f2c7405342d788c22cf20c4c94b14a2065a07dc3c9142901ee03d80ff01f5017e4a0801916bd011600e801b0a0e028c0224037806e028c49e4037927e00dc02d8189132a05fa02dc05700be17c201bc03700b617c2150c93f076a258c31e425b81562d82098c775193503ae09880ea84af25045d4867317ed07e600486451281077e6108a35168106fe3398a36834720dc5ef8bd312822ea40adcbb101e319cc58640bd97262f22042c1f90115009e12d8940801305dc4a181690012252c48b80270ad224f44a0869b04d200a4016c3ab172d009e0b581771286252c0b480090782168401388230ef61bfc363802b11da251a015c93f112a2b7c5048453077d009e0b5893f02ee250c4a5891702e605a4004856912820f042d08647127a009c014802b0dfe0dd405e83b301fe29e45158bd316b62d1c56b8c25106e10fc5cc8bdf17262f243398ba917ba2ce46338a1d158e10b469688f309422f845b288eb163a02146c0802d105235644a385530ebe31cc48e8cc3117e289c45d8489199e34f448386ad176d02f60bb894312960f044a285a10aa6251a004c1771286252c48b816b127e00a401683c104aa1a9449e8009039e168433a877b1282251c37f86cb14ca0ce41dc80bd141e154c17e830508ee12040d1881500ea01cc54c86670976)) (q (ReplayFast.packedGroup 6 0x9042d78a41055e0eec348854e802b34b400a8941015e023c2eb88a7129629b45628a5110b621942f4408f951602cc13183ab010e132c082810308ce06e4171808e8373250426789c70c92282c20b8419070606e410640159a7a287413183ab010e24ac00a85490bae251c4a28553114e23a432386b514da01e42738a510a3e15542a885910ea61ccc655401595ae12745038c2514560dc411c8ac70029023e247808e8497251c33a894b0c8e02bc6258a2883b7252c4a388e9128a19d43238941015e05c43b088fd04f2327c44683cf0d221a3c32a824b02ce076c42a4655914e251c474893f04762bd454286550a6d15de49f881b0e5215da36dc08d18ee335c36d8cd88e5314740eb40b382ee02bc4be8a8b0196021c61a8a5913e6031405946db96e623143dd86da8ceb17444a044f98cea13e22c2c11b02fd0cce2ca8332894f22b413984ee8377330c4e484a711362dcc66581bb0e510e9604383a4896732b44a388c709662b244848ae1104908e66388b19195a251c31d8a01047113be6618cad128e2724253858517ad0f6656b8a1d09dd09fe13f8770847308e433a83d8915b32b40538a0102e732b44a389c9094e05cc15b48ab984a1cf23aec463026e2aa44fc42bd81aa2d6c3e682bc8ca72b5c0678b5b12720af63ae8a25178508e61168cc307b208e433382bc85231f8c37f86cb05210f666618375095208e456484a7195a2f3a1a4c8b707b2194a11ccabd069105c60b880b5047112465f98491096522461ea8724831b252c3b3818c8a8714742a1446b88d62bea446c68715a521fe41a8963024d201665688048ae729642b94349967613941a4422b8a4e31e405dc67b0cd208ac05d483b95922f3441d484d8bb6332c4e48abd011a30a4222484586b61352222c4d910890d263fc84450691211641286011a7a1092411c4d90c0113565fc891b08f2208c26a483b9996023427e882490671fe422045cd91f61732300c4e90c0120965fc891b08f2138c411c4410ffb1fe43ac87fd1269180623c87f90c01202e564880996761fe2402c9c9094e149c45547fd8e5634b2005cab300151f9e0f08ab288bf117c55945b1826a007c00d80ab0b611cf618580f181e21cf4573422b8cf6199c115477d8ffa1df23dec3670e711e6e638894517a22012239c23508e51ca63948bcc845b08b457f87e68c5b18d43de82be833b31c40ce41ad835a183a245c4251a7a24d2237c79b13a6122a0e2c50d0c5a071200ac2c5175225040b6815b08de2f5400a8b5a900b134c1ba44c589a61f0a223cb93088d10b62628a2318ce10b22d8c01b003e16c20f0c42703c2035222fc0cf197a117a3accd530eb111166a884448ff335443ac47f398ce2c7223ccd5908f112a662384a88fcf23c425445db8bb612a23ebcc4711f11f4e47888f88f97311c481422d91e2240a0d3c1a704591f1e5ef822c873b0e7451347c5873a32e23e1cbf119711e4e1e7844e8d6322fc22444478f26111a18cc319129502f63c980bc8a5b1ac44a543e98a5a252a113c22712810b4638082d083cb1f5c4ec41c183ca07021d4c00f07d1090612083a88f2705b45bc45cf89e2173a2d3c6410b9d10ce2198b5a8ad70504355425f8c3e188c5cf416d82da03520eec56b127d076e0ed81dd17f5042e2d3871c8213194c084825f021603da0f9c5450a1102f605e89ff03e51e2650b89650b3d0c7e240831e8f0b252c47e881b11c61d842f444859ab212123c0c94711c61e4a3bcc2a900b11dd61d38a2c8ebb069c5d8472982b62802376c945114e35342ff883f10d11af648986bc890700644a0802112a226445bf404589060112358c64f0ef221d234dc2dd0df20e12235c46b080e10340ac842f07791a66105813f0ff10c662d083188c87250426789508b63008c3128a5684b7118412d459998da251216ac0ab05aa0ef20f9cb93168e07cc2cc421f843e2c322ccc99b1619161666586671799043665684f88217352c6a68431145610dc085810c857b0af4564455b80a620ca0dbc1b70ab515361e5854c8ae30cac3b08a708a9b0a3414945458d6e1abc261452d91b62df20efcc2103be19ec333822b1619043608689548a0b2d6c28245279726226c5b9821f17d5143e402877c8a0b24fc5a3883711b1140e46589c6833b067465b44c989a213243ba44e7914e150465444bd914e12f2098c7e7026112be4d58652893b098c05c8ca4890b34cc273872b09d215c2232cd3309cd111e4a08447090a28940f9444998e21a644a2444781e2250206ac42701a90fde55984a0869f32b43bd43498882138a161c3ab1485067634d819c853f0a7c161433598ba13da199c449077d07860f087d0844f2ea43b7822716ad0b462c28a6a857b2f5c4e442439a7a2cea0f1c8c509e502d605a8015128e1d740f189410c89078e4a58917032d013e49f804f111e0f92036c0a300d907865188b7082e7332c33a8bcc82db0f54518816c816b00540f08947095e02d449f856b08c6078c32388fd0ec223a45108243126629d44a282dd07fe1b9c296817317160af429341e3816a24fc0b189411296111c07d40b583c200544a384af0092251437380b505a2191c53685370aa609e458981e285a302d4193894a83c729b41998335100e1a94257850312b60f1c28788cb131219242cc847b05a102d600a89470092) (ReplayFast.packedGroup 6 0x94423189630542062c2eb81b30a1103460ac893d026e09440a7873903da01cc1de83870392073c02980e5040e04dc49e825103da01d4211876708c6021c1d589170fc603440d58155106a123c53182a502d61e3a068c137127a108c23180a3124205e44a288a7048e24f4128837701a230b42ba87cf12ee157408a417982f20c945fa83dc82f30ed401980da82d71ec41ae415980a624f409b8423048e094423180fb010600e40208057161e20d40c585d7049e258c0008b4d155d054e47189468267118c0998c9f097611ac206414382d602b450c40fb82422502041c0fb129624f404180fb1296050c0a983db047a25020a9c161127903ee49e80b504a2058c48b81791282251c3b381530976072c0ac89171282251c3b381530976072c319877f122e250407d893d128e1d9c0a984bb039618cc2418143189e06944a080fb127a050c4a38767122e18cc62781530976007439a8b6706ce0d5c4a241a5877a06940248b67128905660a78159026e118c5888b2f17da248c00083550316193c2d0804916860304061895b128a0b445f141a584a2058c0d44153928e25040bc89170286054c05a893d08460484128813708c6191447f883506aa2a3458381b082a7251c05a893d128209440b1814f02a604dc231899f03da0d5403983bd17da069402480c1018625145b38be28397073c0e68c9e8363073c1c3417982c224f20a1c93d06f60e04193894b128e245c4a0814305b62f044a285871001050e19583271296245c4a08947064a123c3ad814302b218cc41040fb928205e44a380fb039a252c48b81cf07da22bc2c58ad482f303ec0e781910392072c4658209128903ee09080fa82b324f405a8251029e04dc23188ff06aa01c45a140fb82f206c40b180fb02b106c649e825102c6053c09b84631246062c49980330a3505e649e80b5165d05663c2894682a724f405a8251029e04dc2318355070d053e1d5814f127a182c28d81f90c7a0b8c1e583cd131228640298463026e0944019818b02a617742288987032618946504153829e146c0fc893d05c60f2c1e689891432014c305845d128a118c09b82510066062c1e4894b122e18f41e083cf0672159c0a98bc1010e175c31288a70a12185413485c301ee082c26884c1099a0df464c8a6f03621b8c2024153947e251a0a7c203127a182c0ac894b115a245c588864d128e0c5c2318553047216841d58087078204840a7840b02a605e41a9835909a2209c1004203928a24f421182d90406258c4138b068407118c16c844e84031e4c64c414f927a182c0ac894b115a245c588864d039e251c18b81970fc612ec12886d9029e0a2c0ab8971102a22d449e82510c1605644a58917115a251c18b81971622073c3f184bb0db225c440a828b08c622ac4b185f90402080c45d82d90f2522ee22183a7194d22d64a286e304720eac438808706a6080c2fc48ad88c604dc64889f89157108c49e451b927a108c41a445d85b207e428d422b972608aa0b6cad7143a05b2037c93f00de1172438c07114990d3e4a284d318e231746618b19069e12a23dcc8a912e600fc31f47b3849202bc43889408c5b1ecc31687b90c691c8e49e8837127e059c57589408c5b1ecc31645cd914a17321cfc59b073e2e1a05dcb930175117622e81848523251c44a829089ff1c8c27f871e915326944b940bb979a02ec2a848939606113208bc94716d203843d782b30f2212ec08b488d8a0e011c22c42fd928219cc5d48b93197a029411482fc90ab2bac4a04819849220644a040b5816a24f241ec3d516b620dc45547d38fa6023241dc0910052123a419c1c7070d0bf61ea82fc904b311463b410598e204123dac04916b50e66080803904a2298406d839912e1041662e88ef0209179e2eb85e68e5300fc49f82510e522bb22f3c5e717711ece3d987b5057d087e62e8c71198632b43bd85db157a244423c84e308821fe459d8ac9043e129a40fc07301fe22a231fc93f08c618fa2b4ca1d164a2b5c2238873016a2d6a293ccad014618ec053822f91a6317208eccc3011a31dc29385688233046408e4159965a056411740b5802a02d44a147fb8ca627423accac71272056a350c93f168e10fc5cc883716b62f4c360815a8a8b24fc12885448cc319144a04545807a25d2245c7f909161d62003c015128602d426185450d8e092c35086610c26303c00342338466019a303c93f0c0e16ec3dc825e8faf2f443be455b952635345fe8a2b107a156a0a3c14712851f4e2a88cca8dc3088c3708c208efb0dd45c4839c8ee71f5c51a87d28ee3162c542473381462ba2394c99502fd1b6e00a89430d6a12e4514455b84ea09c407f80670be209a42ad4691922a1df232ac4790ca919d656484791676195641984e28aef07e401744a79402330c253455197a2153e2398b8917991276195876715b5119e4568ac8883309a414c43718316014c4f1424b856e207c5d242398fc61dcc54d889283b70ee43fd8cae83732ff43fc417180a614c44fd41059402040e4a284d3035e1dec4e4883a81671b6c57f808c811f0b3c5654015993600544a08042802b250412386751296191c4a38c4b19d6092c4a2855309a631740ed88e918e205c45ad8107128202bc49f8b47106e152421f8b7107ee239c4778015129624fc2a486a5128e23a4323881b0aee))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc322894b023e0aac0a4814b000224b414e8293140a18e4546818d029e1f6c3ea86390fb21f3c54d895b0b462514453850b0b820fd4437813b07a22ebc204414f92860924419414b928e02c421181a50b0e0eac04386450fb6047c155894b024203ac3ea87d90f9e18e40c687470e72054c1da800903c6079a0a4c11f055619144a581510846048407587d50fb21f6c05880c5127e0f3c41a814b0d2626dc197844b0012069417988df1536256c47d85870756021c3a385c10e72079c02984e1009a18dc3578532823f19144a580eb09a223f4579410d821a047c09c814901d613440ff8af311fa1292086c0fd0fb21f24062893f0db2273c21180eb0faa1f6c05881a503fe043400a8645129617ac11d83e306621abc4a381f516120bdc17685570825043607e8c5d018a2d1c21f8ac70fa223cc23f8b930942239c3ec87c9127e1b644e784230ce6048407587cf0162053c696864517521c945e385d3128e32b40d4837706f606942c38ad71892287424f81e517a6302459c8391014e08d4239822d092213ac0fc8b5b021a086c03e80ff02a62b7406d410d927e20dc5158087143a2b5c4a58ba9172619cc62e84d1168e12fc46380e5036224fc41b8a2b010e287456b8ba9172619cc2688b4705561e94661835302ae1ce404c875b0012079c026894518e2134c0868822836307a447e8ca70e7202643ad800903c6079a0d4c64502a2108c09080eb09a21f643e780b1034a161c2c583ab010e25840d481fb03620aac0f18c3d013d07ee26883b50eb620d40a981270e96128c0fd8a7683ff1f543ed863883fb192c1b6873483f3021c41c8a6683d324fc41b8c5d168e251463884d30e8a13dc5eb84f31045079e03e809f01f20c8c1de41e380a6013439883ff0c9106c656a8af28353252c00483b502a61d1c39c41a5928609242b9414f81fa1f24062893f02a21f6c44a8295128e254c0a741518b1217420a7c3c9064e16d207ec7d516f61f6c64f84bb129603ac0a782cf08c2251c46788e902a206941478407025e056407e41a588c21f545bd87db193e12ec075814f12821ce40a980fd00020a34203813b16f6252c4a080c5127e17442c48a9b12b6142a0acc325160d054e0e4830882a30e5405880fa829f1f545bd87db079e1a4c07583cb079a03f64a588fb05e6250416787d90f9e02c4062893f128e108c46f83b500122e3c02985d10aee0b4c4a28539114e1cc443085c50af103ee0808a8881d7326c07587db0faa21d44a585890b1614da075c5d1128103964638ca281a3280405d40c5806224f43058940806300c44a58660806325040188661128e245c0a880e501f624f40cb82df12c203f43f484bb02a603ac06285870b220f9c53289450e021bfc0d585a112ee320a062c661122e251c0a88197127a03f40a984bb01d60eac09b825101460394044814f133e07b4062845901a203da0a7c917128e05443308197127a03f40a9814f097603ac1d5825101460e1c63a815908b105e648b88af112e05aa0a6c1e903ce2572041c41f015500c63308947006223a407e8940806324f409b846304a219844a3891701460544072808901f6020c4a0832902f20f3c0a6883512c600cc50c80310c7a196c0c580530bae189430a86130b8609a410584d10f3a126464c814f070d05e607d8463104e113a0b5c553063105460a88767128d05464a586608267251423e877882471ac40f184d481cb03944a0405584d21ad402a40e581ca198407e8946822b133c2b540fd92960eac49e842301fa245c3b38197193e072c08a864f0c9a094404380a30dd22a64091855310522a0c4a2869d02aa283c268812906a62bcc0fb8377162a305c3de412392961d9c1d5893d084603f448b8197193e072c08a8a990c9e193412880870146168454d896707820ed409481f70246028c1cc41238e72053c556863302a20ddc1878b150a2a0d9c60d8944822b193c3268963127a094405186d7029e1ba43658463026e1ee459785a107820ed42fc851b02461bac2838b5d049d03f64a58917000203f44a38767193e193432785a1022a01d42fe800112ce2a6c19280fb0db21ba41e582890f3e0aac4a281990e2a145208ac001127a094405189170c8e193432785a11536259c530893d04a20eac5a18767064a053c14e87e30dd2148c3c08a6514d21e641ac40fd928e252c48b8767039503961d5893d014619844a5891701f612ec4a0808702a6118c4a3876711d20944123814f084604dc19c80eb01fa014c49e8661129625040a9894711d204dc211814f048e09443b380870976028c48b8159070e1ce40e781c903da01d403983bd01a21f8c072803301861d6c628800102f1039649e808301ca04dc4fe85e705420dbc2fb850881cb04dc128846301ca0f2c1ee89f90db2046c0bf85d70aba14f41b787d9022903f60a18835147606a40008325023e1f8c07e81cf133e07b403a8073034a2e5c2f8826f020204ca07ec13704a2021c1c381f1066e040403a80fd0f1e07fc0b581fc835304dc128875b070e07c42fc810103f603f2099c1330a0d069648b8bcb18b503ae49e81370846053c1288463010e0eac051894b122e03ec13486b5140e329462883bd070e1ce40f680c5018603ac65d893c81d7258c075818b0d56046c268849913f105e64808c5a822b17ec39040e5826e) (q (ReplayFast.packedGroup 6 0x2f8429585090bee141459c87f3168e1b042138b6511d6149409f893d0306214c69e8a6d0bb231cc1ca8ceb0fae2f441168cad157a02ec2488ac91676177c23c84e3014603ec0dc844083070f445d489410c8e073c0d28bd3127a35340f384bb116616f443683110a56188409f8a6d0bb20e9c639830719d61f5c5e8847d045a34f46568abd017624442488674800b31740d185d9074e08d41ce8c73084633ac1168835157a32b42a88491159207cc0d28bd31282191c3398b930bae1ad406a8ba90e4a2c345ad83f717c21fcc11a839d09222b241168abd13da073c292813f127a001413d86690bfe2e140c18c1d070e2d0c26a898f00e62f9469e41f3877e0f440f98425145634f433384d5170a30720f9c1a517a62d6c06a83f717c2109c5b289410c8e19cc5c98ba90e4a2c34475813f0306139423c84e308821fe459d8d3d08fa2d2c0f4c5b105a9079e3858711056507964f6813f1036238c0f2893d0bae11bc35a8525034a2f4c4a086470ce62e4c06a8ba90e4a2c345ad83f717c21fcc360842716ca23ac15b832b0ece079c36481a283cf04fc3c286470ece33ac66188e310362ea44f681a517a631cc3eb8bd10ee6272456484fd0b4a214c6568d3d017621120f2c6c3109616920e6c53f0b8217b435d40ab88fa0aa40558c06836317b430d41a9891e2c9a0d2c941034a010c4a241a5834a078c05c8587100102e64a081c703c6073405c893d002a06941318043128a06a41d58b110dfa16f42838949036225f41e58b0683c702e449e89410846032c24f41a98aa606a20e6c93d05c225040d8c423093d06a63458b3e812f09dc13e8096834b0eac343868f122e19f449e84b9034a1a1c34789170cfa24f425c80cb0652127c4a041a5870a2a1c06582e30f66304452c40bf8bc62302034c0691282010a034c0030092068c164801900360c4449e803b0bae229c35a85310c2618944a085e3003a2d9c536855309ce168403c83c5072a0e9c332880f0b360e3c12a80ad064a20d41da875b067211844c9812f08ae120417d8069017e044c0fb41a38bae1ad4298895f114e1acc30982b90b92178c0798a6d0aa6139c2d08a5100f2199449d85f50be60efc29a86d10dbe1c7c3f58b6b0f2d063612b847283071ad42eb8837027e193c12b823508e608b42488abd1592139423c84e308821fe459d8d3d02662fbc0abca6d09cd05464a383a70712269c46682b2829f007400d80a3111900c6018814f05b2003400980a90ee9053e16c813704a2118c0188039029e059441382f8829f062c02b8143106a113a06fcaa301bd052e40f89cc8293251c368868105de1fac331413f8c8a250209dc93f02ca047a091c93305c60b8447f411d811a200c08e41218d6e14ea08fc93d127e09443ae410d81262d6c5e986c10e7903d629780f50be61422063c8fd114a1af203ec2df1705009e4a0812100fa073c0138a8112d6030e1d48423106a030a013c941004e02744a18b67128d01f60138941013a250c48b80c5127e0094642807d128e1d9c5468c9f0976197408683391282011404e8027079e047c09a8219027e031c05183ab010e0e94106814d0982282c60a842f0819047e4a08027013a250c0908b670185043626481d916ce25041d480a3010e0b0c34c40c796ce250a061c65d0752027c2478b0714cd027e051850717c501f64a08644804f252c4df81cd128100964a080250b0e1742012c6450ba2162c013894b0b4200943ec807d11721d7c4a3407d804a009c2e8858b05361f543ed8051929614dc22140258756174401386890cfe162c14d87cf016200941bf8a7900da17c40298596804b009c07580270d162f4c0628b4715ae0f5449f843f11e612845f08c49034611fc27888eb158e162c6568947106e0eac6618a1d05361f543ec87db0f9202c45c986730c8a252c2d08ba904ae00043f981f90dc22d6c2ed8025072a0ddc62e86cb097e11cc4e788c7118a12445ff84fd00a2252c2128a71030607a4155892880a334f429b855300fa135463984f917ad009605883ab0b16009c322894b0b4200040fc8b5b0672108c3398b930d1219fc090808719860a6c3ea87c9004a00845b980510996133c05582a30dde05341c186cf06ca0d7c0ab8a0b16c10146013868b17a603145a38ad707aa24fc21f88f309422f8462481a308fe13c44758cad106e252c12b87f30dc2176c4e48a1d17522b1c216867b179a332c61484fd0b16168414d87d50fb634f429b807c804b252c2d08001039e1ce401284bb00a2251c325836d0d96198a028c3bd00a2084c2e1813d076a0024270809f08b2031c0618b4281fb16844a540eb8cc2114a03eccad128e24fc41b8b470dee31cc091405189a214dc64c40258e7216f40a983bd0a0e0ed403e802501b5009e4a085d11282009c06281510f9e02c449f85870b1629e41bf8ca500da0eac13485f10bae014c2cb402782a203145a3843f158e1f44479847f084619cc07e8c5d01d61f543ec87db0f9202c449f8947195a1914086894b06f60c940d28ba90ede161c2c580f311ce2b5c62481f912a6287424f8b5b057a34b45e981a3106e175c0138bc711d60e44053823508e608b424884eb11fa327c47d818d19862e4c66584bf01ca231422284f319b21b1c5eb80510f060a0c3ab81f2821b251c0868151024203ac3ea87db018a) (ReplayFast.packedGroup 6 0x14c435a89310b2215d4155886106a618443db8627092913e605a8b5b127a2b1c49c44f796b6078227ac0c519d513b623082cf08ad139e27281d489c32d1c36041bf92822ea40df42338e4a2c346048bd30e462f72092c233165d0366051839504aa036444c81250a0d12e649f825102522a720f6c21b03d90a0e10682830d2d092612a82490cc912c66388c5d069e129c251cabd09451276488849c894b22b41de44a39222126224ec80907b5126640583da83ab1fe41ed41c389fe24f20b8c171127905360ea81c30299125e00a80b50d4103ae075866118950f6e1ed813f08f108de3f18236892b1f043dd83bf0c621edc3df86f286a30d4449e40318062251a241ca5f1279051e00a8146817b02f41f143c9879229fc4a5446b802a203a22ec4b11622252a223c01513d5050e1718142833700540cd894a844b00541124445839a1da2221c0150bd6252a217c0150ffe252a20fc01509da252a209c0151315103e2a7819c88131f5c3cd43f98aa206721f8c015187107ae49e81eb12950c56250864106290fb601283ec87cf2d1c41e43e396b61f3422343db87b6138a1eec94314b22ae200ac01512790f6e220813e812b02544a540359296193c01a40318062252a099c13312950016002894a834b06944a541a38346252a0a8c15112950486090894a82f305e44a541318262252a063c0c7129505ae0b5894a875312744a543a58db6252a1cec81b12950e662e6894a8217042c4a5438f8f12252a1c4c78112950896112894a870f27744a543858ada252a1c0c89d12950dfe5da894a86fb1e3c4a5437b8e92252a1bbc7e512950db624a894a846308c44a5435f90f6252a1aec5af12950d66400894a86af283c4a54355991e252a198ca3912950cbe4dc894a864f2c7c4a543238e3a252a18bcb8d12950c3e631894a86130fe44a542f98c06252a079c0f312950bde62a894a85e7154c4a542ef89ea252a108c21112950bb627d894a85b72be44a542d39396252a10ec21d12950b46584894a858729944a542bd94a2252a159ca5b12950a964ac894a854725fc4a5429d923e252a14dc5c712950a562a4894a8527172c4a5428b8b3e252a141c8f71295098e47a894a847b20a44a542399186252a106c8db129508263b6894a840f125c4a5420391be252a100c8fb129507fe459894a83f7193c4a541f98ed6252a0fac767129507ce40d894a83d324344a541e79226252a0f2c9ed12950736415894a837319344a541b7884e1dbc11480d5014a02d45c941839296193c3b68c9e82bb34b4426415792c627da07dc8c7183a124461484d509b234f42ef84250ca9025602486b50bae1544639853102ad01a642f8bef0c1d00c665681a50d6a00144c585d7116204cc48689130a4a11bc15b8095034a2f4c5ad87e70bae1ad45c984a117c2190448f82d9027e24f462a8ceb0a4a20dc6a58d4d110217fc45b88870b2a20c45fe843b00d231cc60f87eb074e00c45a386c1021a088c1368abd01f60f4447e85610fee1e9c335884f107e011c0db40fb998627245648445011a332c0c68bab18b9025665680951a7a0b6449e8c5501f6163c04a8d3d0bae1ad40d2800505b224f462a80fb0a6231cc2958b5b0fce2f4c332898b172612843208be1183e05740d286b513162e4c33282550bae22c409f893d14260ca419282d918aa34f4675852508de0adc06a8bd3128224ec339874d17522d6c3f384a117c21c94586822304da2af4488847909c611043fc8b3b159227245f98cc30aa22f344cc8b39140201d42828c5d07f622620aec1cd077504ce2eb8a3908da073403c40fb8bae1ad40d28005116233ac292846f056e109c06a883716b62f4c09f85d50a1201e44a08ba907ee2d94332898b17c217dc5c98b470ce614140868b3911d61fcc370826d157a244423c84e308821fe459d8ac913922fcc661855111fa143463988070dce103c53684e70ac61b7204ac5d70d6a069400288b105b2149449e847d0786057432484ab03460e9c1548a1313ce2fbc0998029107617542478079012a199412a894113160fc426789f0800b175c35a852508de0adc0d2842701aa2d6c5e9813f0c8e27b432685a1172628e44a08ba907ee2d9403c852b174219cc3928be10c42142458685f70bda23ac5a3850516721fcc0f28d2d000a1d843b38cc319d632b437085db13922af456480fb027e10945fe8d3d00d2135463987d281f7139423c84e308821fe44a08b3b0ae234f2002c64d00f216841e0852b174206942eb89ed1472095431086b50a1217b42fb8b471282191c3398bd317522e4c2828b3903ca34b406a8725161a2d6c1fb8be10fe61b042138b6511d618942e1846f0a4a04fc49e80050c9a01e42d083c10a562e840d285d713da28e431086b50a1217b42fb8b471282191c3398bd317522e4c2828b3903ca34b406a8725161a2d6c1fb8be10fe6109c5b288eb0b86073c292813f127a03ec13d85ff14da17641d38c73084633ac3eb8bd1106a08b46568abd0aa2124456484e508f2138c22087f9167634f423e8b4b0266190c0f440fb8c9a01e42d0852b174206942eb89ed1472188435a85090bda17dc5a3864f0be625cc4a086470ce62f4c5d48b930a0a2ce40f28d2d0a4a11bc1df80fb1172079a07dc1a517a6250432386731726175c35a80d517521c945868b5b07ee))) (q (q (ReplayFast.packedGroup 6 0x105420b8892833725144a382f3016a229c6008015128614c42f180790aea16444988967077628cc4c282710572066428b87170e2a12b20afc0b516b607820a4c94716da2dbc4f0862d0c5e1d4c2ab82bf0a6a052437a4089928e3004003893d01121fc4493894107562a1c1c18415082e224a044c0151286251c600800700fa24f450e808903360054003893d17a602d45ad81bb000e0f0c23183c5002a250c4a280b5127a05a42eb83d70e4e232c094815f030906ee0dd80151286251405a88a70a622b142c888670ae906ee0ad8ac71271066e4a3801512862f4c05a8b5b127a24c4563893902b502264a2801517a6250c05a80890bc613e40ad4089928a251c17980b5002a250c4b388a714660eec563852f04ea1ad450f407d90c621642f44007928e300400a894308a613d45e980b516b624f44a28d3d05e6099c03e819703ce07a400381690bae1a0c23489670d1a19e45a483c50aaa147c21f8753055e18b45b8800b09ae2f842e7808903e634b4231838f0e4e232c3768129030a057c656877b0f4612c2044c0b516b600544a180070bae2d2421f894700fa065c0f381e91802251417989670aaa1d4c3168b7100162f4c26b8be101d6099c2348c5d0b52114c346851f055e02241e2868302d224f405188a71a7a13d465684d304f217a466184d104c625041d5849505c213e42b2819b02b6137c4658463025604144098185189a1b1c2f0805b084214a45eb419b889e118a0afc15f0a62164431583f482bf24f405a8b5b169200544a18947032e079c0f48c010aaa1d4c3168a1d17a62b5c5638872800f00544a1894700fa065c0f481e704ce24f407580a3128a02d44538d3d1802114c27a8cad17a6134c5ad8c71000e00544a1894700fa065c0f481e7128a0bcc05a88a7039a057c23181cd002a250c4a38267127a03ac051894505ba1c9c51983c517d2258a0afc15f0a621ad403c8ac50336215c52486bf143e16342c8857c82bf00544a1894700fa24f407580a31a7a300427a8a1d02be1fc43768a29002a2f4c05a8b5b15ae033c1fb8be1128e200c00581f31a5a251465684d318e231742d488ef0ef609b455e891107b61fe459d8ac917e62f345008ac704e9057e56b80151286251c03e893d01d6028c69e84f5143a330c5d583ab02be251c60089270dda25142698c71002a2f4c05a8b5b15ae033c0058c5d0b5223bc0f98d2d195a2b1c1fb827517c208e20afccd703e634b4656894509a631c400a8bd3016a2d6c067800b18ba16a447781af157a250c4a3819703d2079c600894107ee2f843bd89c915922cec2ef83db0ff2352c6a686ed1112210421d843907a2155c1de875300aa0b04249400784f225042f48cc309a2041c5d583ab150e31742d488ef05c206ec15586df10c221241a98ac51a9a249c56b82bf197a033c3b78be10ef613e40ad810509621b1c0038d2d0e86057a0ddc94509a631c400a8bd3016a2d6c0838c5d0b5223bc4a389430756098c661819703d2079c49e80a3114e34f450e8cad04e22b5c65e80cf0ede2f841a7877b10d206ec00a8bd3016a2b5c0678cbd0ede2f845ad810718ba16a45d48947128a229c69e8cad09a624f41af8ac7056e0db20ddcd2d157a0dcc27c81bb02b62b241f78b3b03a90dce656877b128a134c63888ef1986229c4a3893d020a12c4440800683ab2ff42ef81d486db194c4e8810485c31a6c413872708c509c600a8943128e065c0f481e7128a0bcc05a88a70a62178c03c8575033616442bc893114661afa11cc63b096101f649e8947002a250c051894505e634f427a8a1d195a2f4c26980b516b631c4561820704120c5c66182dd12ce13dc62e800b0b5223bc03e823903e607346968447158e0fdc13a8be1020a18ec2588cd719b21f04376407d928e00544a18c0108a6250403e8945128e0bcc00a89430412259c4538941127a028c10382dd05f223341b98ac30656300422981e90d4e107c44184c90b0209a454a8c2d06a209c43898795129501f603e81e7040221f203ec015128e24f44a180eb0146081c17082e305f20dcc195826706da170c16f875b00fa258c578436d802a2f4c4a3893d062e317405a8b5b128a250c10484f7001616a456182f312ce330c4538d3d09ea287465684d3158a09c430a86c717520fdc5f08ac70ff6041213acba9002a2f4c05a87fb127909c64a38015128603ac49e80a3040e0be41b9820906562514179852f07760f1c03e4267927a251c00a894301d6114c1e78279175602d454380a301960eac6618945114e34f460084f50a0a0cac19488270d5a17a41b681e703d2098c28585550ea618b424a8ad704ce014c0a1883484cf13fc2df88610aea0bc42f0881108e2099c160851b04e2159428f868d04e9146e00a8bd3016a2b5c0678cbd0ede2f8462e8b5b020e16a44a289471a7a32b4269893d056e1d64082450b928a251c179893d0a160f1c14a83b50c79142e1dd83c1106914164a38015128603ac1d5893d12820f3403e42758d0a1422133c947128a229c13a827b05ce099c36886d30e1e1c340e144ff802a250c0f481e708a6251c13c8cc3128a229c69e882f09f60b0600a8bd3016a033c65e876f17c2251c3168c5d16b6041c2d48cad128a134c363825f0582041227dc015128602d430886830c2912564a3801512860eac4a280b5114e) (ReplayFast.packedGroup 6 0x9440b988ad13f21b9c4538963023e1154208862900ca046c0be8ab1077a228c00187ef0e3501960c5803900661d6c03240d784a227f406b8ab102ad0496561851315a61e1449e893f04a204dc231818513f222b40b9840700e22fb417a816912c604940008139025a0fb44ed823a824b2b0c2898ad3127a1e1449f818500e2118c09b840704a205cc45682f502ce0fb44b1812d027200044fc81250df603f4236823a824b1e1449f84631586144c5698137080e24f40c2807104a205cc45682f512c604b409c800117da27e4092816b0e5e14bc39680fd03da25da0b5c73f07da1b9c453823b0d6a2e2c14c41259586144c569893d0f0a229c58d812505e62b0c2898ad30f0a24f4297816b01fa25042968639079e05fc0b485d7045e24fa0bfc2f30a5e03f44a08053127a2c6c605802c824b0eac33b89e50146053c49f8251026e118c0d58125030a27e44568407027601c41de83b5023604e40bf80cd103908ee05183ab071a00dc0668585077908e6561851315a61e1449e81690bae259c31e863f127e0f144a08183106a25a409b84bb02e6047a117c11f00e60612115c5e70bae2b32108c945185e24f445389e500a600b2102c697030606e433889850e32220a0f6c945114e1b9c1348c2f127a25043988053005907ae69684d90bbe122c1ed40d1998603445008ccb183a08ac04686b9170903465c9873d01a107561368aff0951073627885d3045e173a086c837021907166618b75139106ee523864a83372b3c0c14199814e09b20c2c13704a22bbc19b417380e607b208cccc302e5045e644870919121c1c08b4077823201da0b8c5550f15057e2ed8aff04d905264cd8b38828f02c406d41019986251445084c51996209205ac5310d6a1422059ccc318e218ec25385db0945005600a8bd30b5207ac62e405595c62832027c01512861ad403c846a800f251c330804f03ea2b0c003893f06ba125c5638054809f001c49f804f0cc20a52027c0b5002a250c003823b128a251c02785570a6a2b1c2aa8b5b127e2d1c5e98837127a287451980b3048214bc1278a6d15ae21cc02a88a713c902ce4a3804f0aaa251433082f30775013e563804f128a001c49f8015128619842298947180203cc09580b30b5628cc2db87530476040415a8535092e051c00380151286125c11d8945056a14d44a387e3029214a402a88a713c9052605a80151286001c11d8945056a14d449f8837168e24f450e894717a62d6c28683bf00aa0b3443985b90b1a2b5a0a3c2b30a5e093c02a88a713c904064a289470cc20bcc02789451466251c3308c010ea6001c49f812b002a250c07980b5106e08ec5a3893d143a2f4c5ad88a907762b5c120852f049e146443980550a1a071464e40b38ea600544a1893f0d4a175c11d89470a96197c30387eb056101f628681c50a521d142a1404f928e19846008753000e24fc0958015128603cc35285d7048a081412c807d0166001c330807d128a251c00a894318021d4c49f812b016a2d1c21f8b99106e03cc35285d70fc627bc563810100aa0cbc02787ab0d5e32aa059c2e701661abc24b804f158e01541f98146816719844a28947002a250c003893f016a2d6c5a38bd3106e300422986a50bae24f450e836f082615fc56b8ac710e601543f88caa80ab32b400a8bd3016a001c49f8b47087e2e6441b8b5b1566250c33084e10f8e2f8431d8c71184e33ac696893d014604ac00585cf128e03cc11d894509a6330c5d583ab0952317455e84a714022b245e68ccb029209a435a8a0712822ea402a83d9145602cc26c8600829334b44a185d7114e092c426412b802a250c0f386b7088501f64a38c010ea6005449f894301e61a942eb85b704221fac303833d1295001e3308941000e251c03e832b127a07d41d58b03090d01f649e807d018a2eaa085c8270652140a080c0b516b61b0400a8bd302b502263f5838880fb001c4a380151286251449e80eb014602240858463078601f40af82dd14661c9c1e28be912c501f600383c308c600544a1894102160f4c13e827704e6251c600807d033624f407580a3032e251417988a70756032c54384cf0292040405a894502d2209c0b8835108321402080c9c708aa0b8c20b8353138a04ac0c280530a5e11641dd81010aaa29a43a94185816a16fc13e8277114e00544a1893d09f618ac504818482bf00544a18453128e09e442187850786118c05a8941180201f40cb81e903ce2514453815f0aaa0edc0cc83c510d6232a0ccc7a90f5a25942268afd08221cec1dc8947046e0b4436c840a82bf00544a18453128e09e4289894505e602d4453896718fe2bf4297819913ae0aec3a083e50611052634d88270e4d02264a28007037600544a18947180201f40cd8cad09a631c462e819703ce07a40a4815f011228045e68bd3016a2d6c00585a911de2acc22981d5039a251400380151286251c0cb8239000e25041d58a87127a120c581823e839b1d4c2aa84f90f8e2f843bd826704f2073463f8a330331099e00380151286251c600807d127a0f0c66c80a3128a229c27a8cad19860eac42682e11a5a21a421e4239802a250c0f481e7114e114c13c850d038a216c29484fa83ab25044a38c01000e24f43f8892707562a1c1c18415082e224a0ddc947180224f429a87f1124e25041d58a870706)) (q (ReplayFast.packedGroup 6 0x47a05bc171016d03360b880cc811305c431680890c6901960b8806480b705c402d412582e2049211cc1710471066e0b8819a806b05c401a437f82e2060a0a8c17102a10df60b88512817305c405c894a85f305c417c437b82e20a0a095c171025500560b8801486ef05c40d2437382e20bca090c17102410dc60b8884c81f705c407d405582e201521b7c17109a902560b8809486db05c40d1405182e20142098c1710261031e0b880c686cb05c41d4435f82e20e92082c1710209087e0b8821e820705c4081435d82e212ca1acc17107390d5e0b8848486ab05c43c2435182e214b218cc17106310cf60b883e884f305c413c400982e200220c4c171031108960b88224867705c41c3433782e20e12198c17106f90cbe0b8837a865305c41bb423182e208c2193c17115490c8e0b88444863b05c41ae425d82e2097218bc17106b10c4e0b88356861f05c4546430982e20d52182c17106610bee0b88326852f05c414b42f782e217a217ac17106450bbe0b8831685cf05c418741d982e20762171c17101e5065e0b8819685c305c455642dd82e2327a16dc17105ed0b4e0b8841e85a305c417642cd82e20b6a162c17105a508760b8821c858705c416842c182e20b0a15ec17105790afe0b88a0c854b05c415242b582e20a8a14ec17105390ace0b888ce856305c43ce42af82e21b0a14ac17105290a4e0b8829281fb05c407e428b82e20a2a131c17104c50aae0b8823c853305c463f428782e2083213ec171180108260b88208840f05c4103427582e2080a138c171040109b60b881fe84cf05c40fd424b82e22b0a122c17103f109060b881f483e705c40f9423b82e22b3a119c17110f908be0b8887483d305c40f441e782e2079a0f2c17103c908b60b883f2841f05c40dc41ed82e2114a019c0331279077e116894683b705f456441d5972625045d48673046507363b1893c8383287456b82c512721ed45a441bd97f2246c3fe83da833f077c2ed41958bae2bd43288ac08327335c5eb82b70676016430e848c82ff11943fc417d8922251a0bcca930e7105ce1d68b8082e32504322416b837e02ca0b0c3e7127d057666b8cd911362a3c3e0801b14a613941ed87f9167634f40adc3c3099e02aa0abc8a705e604ce02481a5000a04ca0aac3a7034a29f435485d70b0e0a740fa82d9085607ec0dc839900921ad40aa83a7034a29f435481f50b0e0b642eb842b03f606e41cc80490d6a1764374837f18fe1f84225835707d22bdc2dd889f111e14243048053109e0c4c18241558bb21f8c374837f18fe1f84365835707d216ec4e7850907622d420a2c513127a09e464c8184825b04e44a28137127a094449e812d104e284a09cc6b50bae14940d2893d0346178c05a86250bee055c145800100f104b623186b50bae24f40608c82806301e401840619282083c0308152809b013454b411f87e628a208dc4f303d5038e1fd8154816f24f41f980a31426291456b80cf197a1dbc5ad810712820ca4192849f17a62f840e68a87074e05340a78bab18ba038c15080cd0a4e0e4456389410ce626f40a68ad705b22ca41cb87ef1756317405183a1063e28745d48837195a0c94194832b19d6042407183b502aa0f0405b8b470eca11cc11a822d0236124456484fd106e0b6418e8993078634f448884b307b612fc5c287f9172631cc59d829505e634b40b883ba8237085c1b5839f17762bec26081c1154e0cfc1c48cc302b9038e16c8b29072e028c1d08941063e07241e68993042e0e7c0da84c10382084c523836516650336024883716b606945e9893d019a1ad456b80cf0ec6056a066c049106e175c5ad81a517a624f406a815b09c2258c128813708c6320c060c14300660dc2040c9410756020203ecd3d00f9023e50e8ad7158e1f32040c08f16b602045a38c48811f24f450e8ad7158e1f32040c93d01460f3c0b0816314ea03040d0808111fd01f66388ceb0f362f443e58abd12220f6c3fc8b3b159212446568bcc80cb24f403280a30a262b0c64c83cf08aa12dc19c86e7033e01f41dc81bd075e0e8c23d8b5901c501f62898ac319320f3c22a819f096e24f456b807d05f6064c5ad845f000e2e4c2508c71127a28742898ac319320f3c656898f0ce605e467584d3089e023c5758c5d17a6169c5f08ac70ef62c641f181d51752051450089d91a7a2f3459c8c41096501f622a8339010e2e42032c5131586326462b879280b7015c49e8785026e118c1288173081a22b403e811f1246189408d85d7016a0ef405183ab00b5015e02b86d9018224f409b846304a20bcc37388a71586144c1e783cd07860f241f585e913120e040c2820300ea01c41da82a111960f040a180330bae0eec029818b0a5a06540f3845108f625340ed823700c9015e3c28463026e24f412888a700ae030449e878508c6094437388a71586144c25d8c99079e102c22a84110c521c9c22786f105c621a43ad850d01462cbc3a9807514c22ebc14d85c3084617e202bc18502e6101c2028071079e20d41e182ef028600cc5d78057031503062318c3280fb24f43c2818500e2118c09b840704a205e45618513018224f4038816512c6232c03e40c1800604e40c580cd01820eac1c5407d82f224f40518be880cb1e4450d87af0a1a01f46558287111e310a001c463026e101c36c818500ea) (ReplayFast.packedGroup 6 0x99449f8941004a1f8c17186cb0dd2112c1898339029a1f7442e886106a60c7c2e28b1505e2317c1b1403188ba302c2648ac718d6013435880470eb603b42de867b16e632b40e287c3118a231c07284eb023500be49e802b003e251401683b30042330c1558a1d15ae009c5c98b5b096a2d1c49f88370942251c1bb8bd317c2043412080430fe619044758c7317a210240ef89410ce62ea40048d2d193216f40a781c516ea32b427583f9199630a40f584f3118a2b1c358402d8556251c372844a8057007c4a2893f128e08b4054401f927a007c01088a7127e251c1bb85d7045a2504012802b015231ac02983730df20ad4016885105ea17042f68614805b24f44a3822d127e09044a0802b004a02a400f8c6b06e60b8c0298121114e00bc15a85c3005a0a1c16e402f927a00944a3822d127e09044a0802b0152007c19c80870766048410584cd09820dcc017826706fe1a7c13a82870a220f7c60a402f950a0eea015c947004a00c449e8021127e251c1bb89410056133c69e84c1099a009c5c98b5b096a2d1c41b84a117a62f8408680430fe619044758c7117a21e6c0ef801f010e28743398ba9001234b456b833901460eac0a687330636281c515805f0f8605f4275891107b61fe40178b3a80bf0ddc5e98ac7089100be3e1805e805724fc4a3801f1282021c09088a7004a00ac1058275050e170c37c802d927a00842e285d7158a090411685110c461854029802c803f08b449f85d7128e0ddc4a08025005e1c1400f402f845a24fc2eb894712820094605802f01f900ae4a3822d04820b74015893f004a2a12015c37301f9002649e8027127e251c4a085d7045a0ac426882e103e60cdc0cd830f0476009412087e3065e1b5c374842305820ee40318945150e298c015893d045a251c15884d1128a0b845438a63004e250421182410476072c0f983c1086a098441a83b50012049c048821900c100ae07e86cd01d20c4c42483530b4a198c16685b306ce00ac06c829080c71dc4173405f995a0392021c93f106e2e4c5e984e104ad0096012893c807b103c04288c509d223240bf83da80771df43cd402781d6251a010c0c5127e00844a28049128d0086013893c803b008400e828f04b500c61168316805f090415586f6803f09a413580f509b9002649e8461128a007c2e8800902ae251c120802f007624f42e8802f0646055c4a2801f018a24fc4a38241032e0ecc16481cf04ce00c455086e900a6093c18c82990ebd00c649e8461128a0b240188b3680770b740c882d1025e24f42a68abe806324f44a283b3003201cc325836116860da41a38345049a094c02f826f061900be49e8c73034617444a2804317a6055c4a38241032e2e4c00f80c5127e20dc5a3843f16b62dc4270830b01e22acc2508be1184e095c2048315101a330c0178d2d095232b4018802101fe01cc49e85d1128a010c0ab89470482065c04385d70152028c012854d084603646288269051500c649e8cc317a625141d98461059231cc188827f05d634f401d8b75038a28ac275891107b61fe459d8c291996095c1fc402f82ae251c120808707660ca431981cb005e24f419489470482118416483110e6a0bac01d83bd01de0d9c14f402f83fa24f200fc93d128a00242e886d9051e0a34115802f006224f400f85d1128e0ddc0ab8241032e08ac147894500121b64146802f0a0e1d6c1d98087015200f449e806d0e7100f640a8255127a0ba40a38c05051500c649f84b90a8a00f412880df00c60b7a00fc93d003e0a3c4a280090db20a342e8822b005e251c4d782c900e601c41de8311076a20d402383b3060201b40b8893d00620fcc5d540318092175c21783ff078e34b40978031047a25040fc848108ee24f419c839501a6175c21786b5127a0ce469689410ce603cc097848108ee24f425d81ff05da054c629828f02260b92079c20100922ea42eb842f17260f1c1ff803103f208f41f48cad0d6a149423782b708fa06945ad8bd3127a03cc3658135047a2184225894b0fce07842508be10c821c9458688eb19d604fc47e8ae31096330c6a681af157a244423c84e308821fe459d8ac90a4e272209ac617169e1fac331882f04bd034e2f48c9905da054c147811305d2228a017c93d0ba2055c4a38241032e026449f893d128e17440ab8241032e1d6c2de84bb026a0864069893d0ba2251c1bb824102ae065c3ad85bd0c72083c10c801b04aa00bc09e821309a232641558a9b051609a447240d3953207da04cc93d0eb61d44038887f076900be49e875b10e20ed200fc93d0ba2055c0f9802f003e0b844a3402f839e0c9c4a3401f927a007c0438945076607cc2e88157128e09040cb83270c66329c28380c5127e175c0178403080202a40f8873902f20cbc069833a805f24f4134839b0d6a011c635401f927a17440ab801b003e008c4a38241032e18cc04c8400801324f4004802e834724f44a285d1034601244a341a3927a24920abc93d045a17420aacceb02ba02346658cad081d04ce0b88156825b05c409940a982e201242eb81a503ea10ac1cc81b903f6055445380b50e0619bc00287df047a0fa2006c171018a069435a85d70a4a04b449e80a9042a068c4a282d9001a1dd20a2c171028904e60b88138870705c401843819282118449e82cf084620d422b411f82e2)))) (q (q (ReplayFast.packedGroup 6 0x88c4e48ac909fa029c62e8395023e0d9415980431a5a07ac5e88154814f24f40308001003601b435a85d70a4a251c00b8989005209dc15b8cc31726078c5a3810d17a603545ad8ab309422f8465682230c8223ac270883705b20b6c2cd87ef059a34b40c68370800b000449e806d128e078c00d86b50bae01e4145852505b202d429888a7097a17b42fa80a702e20012053c38314da34b416d8359047602fc1424017927a000416c8011002e0e9c2478486809f1ad411282950b06013a036c001127a29145094063927a043c4a0404984ce24da01ec93d079a0f2c1e7824b127e0a8403880c4803f0a6413c401d927a028c28380db04a2052a00dc941127a007400d83cd0796108c4a382a1076a0a541e080b703110076000893d00360f0c1e682d9003a06ac018401d9282000449e8061128e32b40318bd3158e05b456b8cbd11e62e4c2508be10c820b1c62e85d3143a070405e80a702be19cc69e893f168e01245ad88370a8e11cc1ae8ba9097d006e4a380b7195a01cc5a3893f003a006c18e819680372e4c00d401d927a25040318bd300e62d1c49f8049106e2d6c069854717260eb40368087029a036406f801c8037250449e806100c62f4c56b8ac7143a32f40b688f3034e2f8423f84f1009220dc2b488eb16b62ea43b287f30dc2057c1aa8673003e2b2427e803d128224f40308049158e018c5e988370ad22b5c5ad8a1d0eca19cc216840f00da226c5ba801b1a7a06f404280a9097d00f64a08061127a2b5c50e8ac70ce6018c5e9804916b620dc2b48cbd02da23cc0d38be117521d943f986e106aa007c23f84f111d6057c56484fd198610b42078ccb04761cac0f985d7007a023425f86b1037a317463982ef114e03940b882f281cb0acc157829715c6146428a852f0cfe183a06fc001128224f406c808706720b6405183a10d2a264c10b8bbb12aa0cfc1a681b509b5036618f8940803b24f44a0806119860eb4043814d1a5a018c5e98ad7158e287465e816d11e601cc5a381a717c211fc278893f009220dc2b488eb0fe61b840af8abd06722d6c339806d01b2007c56481eb09ca0f6c3fc8b3b1a7a270400e8941127a133c1548a7108fa021c1d680a308b6107422a8b6113e2329c0a0883b02e500761b58a47011a006c66583bd08e6007462e401f906e007c5d4842c81b3250449e8431037628aa069c93d05b2028c1038196818b05144a040a1927a2e4c41b837717a6095c051804916b60734014ccad16b62e4c25a822906ee2f4c5f08107085203540df88eb0152029c0af88370052095c02180b9001900a603085d70a4a32b41bb82d908e605f456484fd00520db463980a10c3a0e9c04540b996b60fec27040a180c211cc11a85ff0e9a0adc5c28c1d007a07ac1aa8cc28053018449e802906ee0b640be8ac909fa0e9c045811f01420994096402980c2175c29285ff101a32b41bb82d9114e31cc1fc83a7011605f456484fd01420cdc01440a9927a00041638c5c814318743a686231412187c2eb85250bfe251c0508879128e08ec0f982e30b4a17b41458583057a0bdc131827105261e5c36a40a19a5a00a44538373070500a60308d2d128e0e9c65682d918e60fe40be8ac903d6139460e83db170a1fe462e8b3b1a7a11f424482cb00520e02045c0610bae14942ff8947195a02d42848c7317de0fe469e817d159213f40de891107b61fe459d8d2d03e60d5411d88791986169466585b3011501ce000893d1426209c4d04067928224f432e893f16620a82031c93d12821744123893f0172251a030cceb0003250449e80010ba1006e4a0801b02b5011e0ba8177008d01360b781da808f24f405083ab0196123c0188b8303a630aa018ca7b127900be49e893f00722952009c93d0026005c0e883dc805b228407d402b927a2e4c5638a1d15ae27640a44027927a028c17c82bd0df60982012c93d12862eac0004021893e24f200fc4ef04e60462000c0c5000100260d5893c800324f4656802d0d2224f40138b9300422d6c25a8b47127e20dc250894706ee2f4c5f085d7021a010c3f9864111d6007c6398bd10812077c0048d2d07f205f4275802b128225141d98a87029a0ce4000802f01fa287456b867317520094018826904de0a2c56386a30d521ac41a48046805b330c015801f128a0ecc50e8ad7004e2e4c0108b5b096a2d1c49f88370942251c1bb8bd317c2043402187f30c8223ac6398bd10812077c4a08673175200240a7802d158e1ac2023c0e509ca093c1ed80530ff2279c1214031927a31ac029824e805f24f4015801f128a0ecc0108a1d15ae009c5c98b5b096a2d1c49f88370942251c1bb8bd317c2175c086822d00861fcc32088eb18e62f4420481df004a0b644a08673175200246968c0b098e2b1c63586b1008e00bc40181d9195a0fe4463817d185213ac0f584f30146156c03384e507b61fe459d8d3d08fa04542cc80e1066900be4a08cc3195a00b669683f9118a231c0be8bff09d607ac2798bd704e60572000c93d0056287456b8027172600845ad84b5168e24fc41b84a1128e0ddc5e98be10bae043411680430fe61904475801f18e62f4420481df128a25043398ba9001234b40128001055600b46618a87076600c449e81cf005e09c413684d10056007c4a2802d076600845438947045a0904155833d04b2) (q (ReplayFast.packedGroup 6 0x3c006800b000224f40308029168e10fc0528229127e00d45e98be1012606fc61385a71a5a2d6c0218bd10076077c55e8bab00c2001462e88a10f8a05f456481eb195a021201ac377002d00a64a08029048e2f4a014c013128224f40008061000a003c01a8b5b096a08a46568d2d1752126c0148cd719b2226c40187c117c2173c025816510d60b5c69e8c5d0c3203540b5404b928224f4002800f002600045d4849b006a2d6c25a822917c2173c0148cd919ae1f04401889b0846232c0188941000224f4007800500c2108c4658d2d002208fc0c78d3d01aa1864392821e806b250449e84230cba2cc40b188cb14ce19240d0892e8053250449e800108c6108c014886b02160eac5c14029800a003c009800d1282000449e8ba909362d6c25a822917c2173c2118d3d00520014005893d001a005c4a0800900c232b4231813704a234b40b485d7045630cc02e81870c7a31743bd875b01320ed441a84d316321f2c597813b157a28ac0328911038a1262014c029002624f4000800b00c200344a0800f000a005c0048ba909362d6c25a822917c2173c6568423106e04e406a80a3175606fc0658c5d0ef628040b7819912c6040c1ae8cc31142092c1be805b04ae020464c402980522cbc0e488cb054200440184029928200140078013000224f40048d3d114e2ea424d8b5b096a08a45f085cf084600a4413816507562e0a014c93d1282002400b800500c2003c5a48463026e09446968181186601740c3863d0eb60ed451588350bf204ec2e18065158a087c56b8890803f00044a0893d0146032c211865d14ce232c43b804b0b360324196401b802e00244a0800d02e2015a00bc9410ba224f200ac009112a14c4453846f0a1207cc2f78284802719cc4a0400f972600360028006801700146384009928a00164a08001127a0b6400289430026071c0578ab902ee1dd2002c93d1282001449f8009084620d40394005800224f40308941002e01b400d894703c6109c5ad80d500162acc5e98cad0d6a175c29282d9000a07b413e86a5044a04ac00a82d3009e0dcc365833b0b0615fc155824518e6007c17b8cc304c6089c1d3842306be05445098be1162e08dc0668c5d03ae064c60f82c312e2088c5008d2d0cae0dc45e6867b0cce2da4485873914d201fc04d859d06f10016000806100da2d6c4a381e301aa2acc5e98cad00361ad42eb852505b22e4c250864117c2001412c82ab048a0e9c0078cc3006a00044a0893d08462e4c00b806d03c6003408680e3168d00360008061003601b435a85d70a4a251c13b82b7001e330c1d38005048a0aac0f18bd301aa2d6c5598b9309422f843208cad05b223ac0d78029128e001412c8cad0036003404a40299996023400687f30dc2272456484fd005100d605081bf0fe6025447586e11996057c045817d0c3a2b2415b84fd011a00a2006c001172601b44a381e317a620dc00d8b5b04ae010c05c800c80531ad40de81eb1a7a08ec17b886500d1003e4a38005048a0aac036801b0bae1ad41be80c70dca0bdc1438275001e15843d787a70fee16ec2c98508801f000449e8941128e0014155824506fa0bdc1438c9900da006c06383a703c62f4c06a8b5b15662e4c2508be10c82005c65686b50bae149416c8029014202b40588989046206fc3f9875b053a04bc0f788eb0dc201d40af808b0c4618743cb89a2800b24f44a080170846001449e800100aa01b40538a1306960e9c0f489470496006c063837d002e078c35a85d70a4a0b641e0800f015a063c014859b06da09dc13d80350fde0eec14c85c105ee1824143861f0c46255c19987f70d8a1d5418382ff07fe02a2002c3b507f6000449e894100c201b44a381e317a603545ad8ab3172612845f086410bae2d1c08688eb09c201540538a13069a0d2c21183a703ca0d546968017195a006c35a8525106e0b641da875b106a0f1c0978079000a0e0c1248c7307fe196c51e822309da0164048815f18ba2ff455e80b7128202ac16a40b79a7a24441ed87f916762b240c6817c8153014c2a040a7800224f44a08061128e01541aa8d2d1006092c03681e317a603545ad8ab3172612845f08641002e32b42eb801b0d6a0124182812d063209545d481bf07fe229c2118221078214ac475838118e60ed43ad850918ba088c0978a3d0bee22a4500819909c2010c08b80bb157a2e1407d4055927a250400b842300aa00244b18c8280ab00040308cc300da251c0f18bd301aa2d6c5598b9309422f843208cad0bae20dc00d86b5168e1384086830b11d6029c1e38079053a0a2c354800518e6309c111819f015224f4000806100da251c0f18bd301aa2d6c5598b9309422f8432085d7168e0434475883709c20c2c6398cc3195a309c0cf8223074e006c35a852505b2079416d8a130326272456484fd00aa01840368b5b0956010c69e83f906b606f202acc5d00aa2ea40684055837a07ac69e805500d20afa054c049025a010c1dd8095113e2294295817d1996130c2848ac9011a17b427e81bd03d6211c11d81f30b49029e000893d002e01b44a381e300361ad42eb85251312029c639836d023e04ca053c061127a2504000806d128e078c5e980d516b62acc5c984a117c219042eb8b47021a23ac6568cc300361ad42928017131200a413b82b7035e108c1da83c101fa) (ReplayFast.packedGroup 6 0x1a5c0c181b90546261449f803f0e2a09443c6401980160014007894700c224f400181cf003e00cc0268a1d15ae34b46568bd316b612d400c85a7009612845f0822302be2af40108803005a24f400689470f5e092c4ef80550796258c00d402d927e00340058061001e004c0028017128e20dc5d482231a5a2d1c021819d00be03ea001c061001e004c002800b0012005c006893d128e250400f8ba9009a028c50e8ad700420df46968cad17a62d6c25a85a7009612845f0822302be2af4401824b0c7208bc1e78125106e2b1c0e68257033a03ec35888a1168e27f410a80028057005c0048941128e0084125802d007a005c0048941128e003449e802d00a600840e78057001e002c0048017001a24f44a380050002099c00f802100662ea402982510f5e013405188a706fa012c5e98b5b096a00642508be1184e169c401824b1a5a12ec64c80510ea6179429780750c1e298417d802b10b628ac070807c807b18e401e812480af04944ef83cb079a0a82016c00b0012005c007893d128e0014000801f004200cc02982510f5e013405188a706fa34b45e98b5b096a00642d3804b09422f846138803049620dc01681cf04ce015c25d8c9900a21d4c29780750af6298417d81cd10b628ac070825700f9015e0068017127a175c231813704a2277c02a83cb106a258c060402d80162504006800f127a00144a38061003e20dc0108053009a028c1be8d2d195a2f4c5ad84b50032169c02584a117c2088c0af8abd1006092c31c822f030a0f3c0e6807113f222b412b80d7033a00b202ac941001a251c49e8001010e0eac0c2807508c604dc12880a313f222b4198807702f61fbc01c818b104e0e2a029c00500c2003c0098947127a0034005801f127e20dc5a3804d143a2b5c6968cad17a62d6c25a85a7009612845f0822302be2af401088031752010c0ce80fb158e1ac2019c93d001a0014030800f0026002c4a3804d143a2b5c6968cad17a6007c5ad84b50b4e012c2508be10446057c55e802110062ea402b800b00c200144a3893d001e32b4025801f16b612d400c84a11a5a2f4c2d38be10446057c55e804d0c3200cc0298021100623840a1805900c224f4000894111c20e54167805502fa2b2424e81a910d634f202cc16f01f62284047825680af24fc5a38043106e067407d8ac70d610156002800f17a606740e682568067006400f8055000a005c0048941128e27a435780210a1e229c373824b0cb20dcc3fa80331282251c49e801700120dcc4f486af0042143c453837d0c1a156402b8017128e00243738a0905c61eac368873f0cd9015e49f8125026e15bc18187290cfe145407e4033956a185429a85c10a021bec51980fd06fe00cc31c837b04ea0f3c42081250e9e255a02ac005002e00244a08947003e008428788a70dce092c32c83730fea08e42848541143e1bec51980fd06fe00cc31c837b04ea0f3c2dd8124809b00144d44019927a03fc002801f003201540358347068a0d0c1b48361067e01344d4893d002e250400483c30672053452780a3099611d413480f90106282c3c380530836170c39b404d928e000449e800f000a002c030801f16b612d40258cad17a6200c6968d3d009a00144d4404d986a0e5425085a718ba2f840cc8223157a00044a0893d000a018419c8d2d149e028c61a826f02120e54026849c80ab250410d807f009f323449e403b801e2f4c01d81be8097007c0078bd301aa06fa024c5d7060900ee49f8b47012500ce00b837d06a100a600b80090d6a14c40248a6d00520eea018c00f00260014005800d00c2251c6568ba9093606dc5e98be10b9e088c0af8abd008613840ce880519962b240de8b3b011a12bc2734025800224f454880248053002400b88a70bae17040d882f4804f004c4a0893d001e32f405283d509422f845e38bd30e460274572830a8043251c00ac93d002e002401d802900961ad429886d70476079405183ab002a00044a08009002e24f401484230146032c1d5804b12c60dcc01983c700420cac104869b0f7100860098001001a250449e800f000a01840048017005200ec0258031006607240948b2b06aa330c69e80a30196108c4b18251084e0294114802117a62f8465684d31752126c62e88e703ca079c0f482bf09a2098c5f3808916b62dc40df810516e6118c1e681390dd61d2a00ac93f0bae29b444a88a706e60c2404b80790776009c49d85350386007c28e80148067250449e800104a2028c06583ab08461b5c11d88cb076a081c11b8033028625c407380dc80632504000893d014609441d586d704762c0c4358207006208dc019814312e2039c06e404b8026002c00780050012012c56b8cbd014a08a401a803b09a62ea424d8c5d11ce23bc656877b02be2b1c4a08001127a0014009800f15ae32f40528229006a32b43bd84230146032c4b1824717a628745d4816d037e05bc02788a11672276400f404f80c224f44a0835d1a7a2c0c40b404b927a00044a0803b014600a449f8b47106e2b1c62484230196012c49e800d00120014030800f0026002c2698c5d15ae0bf458c83d503aa28041ba8cad02de05f45d4849b197a029411488e711de077c56484fd143a095c450808506ba0d5c69e84330501012e0108bd2807724f40008baa806b24f45f08bd302ce2152014c01f000a))) (q (q (ReplayFast.packedGroup 5 0x126c04e81b717a62f84278835519860f2c4a78b310076134c65681048053005449e89410006251c00b8a670cba108c150819b0052005c004894707820dcc07e402984ba007a00ac015128d007e4ad8017128e007400181f303360f0412e8131077608742d6884b0b490076001823b128d006e007801312821c94586824717a500665e9802b17c1001e000893d000e2502001c00f000a002c4a08009002e24f403089471a5a00745e9801f16b612d401480d50b4e009400184a117c20d3c55e801b18ba330c45383ab010e32b43bd8019037e02cc0b784a71a7a332c56484cf090607ac0ca814300822f6a00cc00b000a01840078025003a2f4c00f8b5b096a00a42508be100060064656877b15ae34b42d3834f157a20dc62e84e102c228042538ac903d6095c080402b801e10fc05284a08053003c0058941000224f400280610012134c00e8bd3004a31745a4843f014a11fc2d488ef127e32b4231801b0006108c69681b7006a00a44a0893d001e108c033801d17a603540df4029816634f4435810b07562e0a00ec941003a005c1bb8946803b091c49f401b928224f46a58d4d086210dc21c801d0052006c0158bd28037002c030800f0012251c69680031986007449f8cad1a96353421d888b151e134c5a4843f014a11fc0128c5d0b5223bc0d78abd111210e45ad89b516e212845f0801b0d821cf2015c3f1005e28aa014c941127a24fc09b8339008a2fb40b1821b00fe018c523806f0222013a00ec9470012005c4a0800f127a109469e8d4b1a9a10e421d84d30672000c6618d2d06ee2f4c00c8ad7013e028c1d580870a0e033c5ad814d01ee09bc08481bf00620e4c00e401b928e0014030800b195a000c6a58d4d0876222c547802518ba330c0b78ccb011a119c0f540198012005c4a3837706e6008400b80290091000e0018019048e250200cc947002e000c1bb893e800f011c5754003801225040028017128e008412586e706fa00cc3d7802b04d2000c133820f0cfe006425d8753055a1e9c5198171128a229c3738c2f127a028c03d8ac30a26143c179886904221cb400385bf128a1e1445383c907a60bcc1dc8c2f127a1cb400d87430b7e0bcc56185130a1e1b9c45386af13d200b43578ac30a261eb41f2879704060812016c02d1586144c10187ed040900b62bc820d050622141f082a30536077415d401b812e24fc1288137003624fc09b8513127a251445384bb0606060c0dc8967130a06b4394401b806e1292003c6d30a1a006c5618945127a001c25d8203041a15e401681b903f60a8c4c2893f0e2e1c541908184805b1abc2af869f12ce24fc12384c68037) (ReplayFast.packedGroup 4 0xdcc0164005928224f40008b730cf624fc5a48cad000a24f44a0893f0002108c1e1801316060562002cd3d000e206432e84b9001e000c4a38017000a01845e98355198610fc052847f1752006427b842900360412003c941127a000421188cb05420f2c0ac4001801624f400b8009000e00bc49f8463026e0944000805d007205a43bb80b48017001c017893f026e00a40008003128e002400b8005127a14c449f8021114e066c2f18967146601e41dd80b5057214844b986d30e5206cc3d04007927a003c0058005001a251c0308009128200bc49f8cad1692134c0008b5b096a00842118ad70756021c00380cf184a009c5e981d50b4e2ea4111815f0022005c4a38355000500466618025100a05bc5648ccb09fa04741b78d3d00260044241402f80520004016c009127a00744a38003002e0b8c2eb8021004a0cdc0cd8a33077614bc542843504c2028c17c87eb05ba0abc33f82a4805300241b98946802724f44a0893f10d60a82000c941127a00042118029064a19744658487127a000c4a0802908460c941e5865d119600b401482a71a7a0d04009402d85120ff4091402b802e002400181f312b600b4536882d005500b600b8009128e00740018a6d0c0a1692015c84b0589004e00b89471282003c009800300120014030893d1752)) (q (ReplayFast.packedGroup 1 0x66c00f4001927a25040018009128e005c00e80050002008c21180070cba232c0f981590186299c00a83c103360dcc07e802b0465001e0028009128e) (ReplayFast.packedGroup 0 0x9127a25040018947002e108c0028001106a0f041b9801501fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000002000004080001000000004000820089000000020000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000002000004080001000000004000820089000000020000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000002000004080001000000004000820089000000020000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 84, 87, 91, 101, 107, 122, 156, 175, 182, 205, 231, 234] 0x48000002000004080001000000004000820089000000020000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
