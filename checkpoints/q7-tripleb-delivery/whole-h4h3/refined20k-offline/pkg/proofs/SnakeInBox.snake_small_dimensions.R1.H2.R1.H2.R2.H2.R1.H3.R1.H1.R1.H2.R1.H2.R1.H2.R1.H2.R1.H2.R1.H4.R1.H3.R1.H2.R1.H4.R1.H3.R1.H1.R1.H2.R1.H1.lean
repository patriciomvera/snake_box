import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x14e86c)) (leaf 0x1722dc53897)) (.fork (leaf 0xc21742681d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1922a444809) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da344668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xee1a433863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x10d1a7) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x181efc2a8)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe619431823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x116a2b)) (.fork (leaf 0x12223c46889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d21c434867) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a472869)) (.fork (leaf 0x17627c4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c63857)) (.fork (leaf 0xf61cc3585b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1518f2)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2781f) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2744d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021e43b869) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2b5)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xea1a432825) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e6394718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233c66851)) (.fork (leaf 0xe618c29833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61b435863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x420740c815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x16fed829e)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfe17c2d857) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19a3144684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17e27c4781f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce1a433827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422644b889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x129822))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1887092ac)) (leaf 0x1762cc5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1a228448889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61d439833) (leaf 0x12689c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b232462889)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d638c658ab)) (.fork (leaf 0x17a2744d81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021f43d86d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x19222424809)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 54 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17aeee2a4)) (leaf 0x1822e45a899)) (.fork (leaf 0xe619c32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19e2444788b) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3446784f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1aa33462845)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62744d88b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x6a054)) (.fork (leaf 0x17a2b45288d) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca1d432825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e63ac71863)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0x120890))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1be2844f897) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c4d85b)) (.fork (leaf 0x14624c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16ced229c)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3446688d)) (.fork (leaf 0xfa1b43284d) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0xde1a433827) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4b817) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469853)) (.fork (leaf 0xf21dc2b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x10ea1b)) (.fork (leaf 0x1d22a452889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1857032aa)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023846c8a1)) (.fork (leaf 0x14224446889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433849) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239454869)) (.fork (leaf 0x1422744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x18620c21803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1776e75cc)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1021842c821) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11b806))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021e434859) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x5702e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2bd)) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1b432845) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be3746d85b)) (.fork (leaf 0x20220438861) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 56 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(start h 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x172ede2a0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2b84f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de3a473867)) (.fork (leaf 0x1722844c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e635c69893)) (.fork (leaf 0xee19c2b837) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xea1b434865) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61cc31853) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021f43a83d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xda1341680d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 55 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e6f52a6)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac32863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c437869) (leaf 0x12581a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c32829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1ec3985b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x15224444809) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1422741081d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x16bed029c)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xc217c2d857) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13623445883) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da374688cd)) (.fork (leaf 0xe21b43282d) (leaf 0xce595242))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e26c4781f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1bc34867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1722a453889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1558fa)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xd619c31843) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023846f8d1)) (.fork (leaf 0x16224447889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61d439853) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61cc2d83b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12620c09803)) (.fork (leaf 0x1622b448831) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 53 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x176ee65ca)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1021842e851) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3746689d)) (.fork (leaf 0x19a2744680d) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233c6588f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4e89b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x4e01c)) (.fork (leaf 0x17a2b45588d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2b9)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x12781e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61bc35863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a859)) (.fork (leaf 0x2022043c871) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc59893) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 56 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x150870)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xbe16c2781f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2444688b) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3584f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1722644a889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc2b837) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15787e)) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1ca1b432863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1cc31833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1538f6)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xce19431823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19e27c4788b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3446784f)) (.fork (leaf 0x108a0f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f821) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e324638c3)) (.fork (leaf 0xf21a433865) (leaf 0xba56d236))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62744d81b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x79072)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c52865)) (.fork (leaf 0x13e2644b893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10f1a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d633c6584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14f8ee)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xc217c2b81f) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da374668c5)) (.fork (leaf 0xda1942682d) (leaf 0x122894))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0xee1a433847) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x110197) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15687c)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xe619c31823) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a224446889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc29833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b232463889)) (.fork (leaf 0xe21a432849) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10817b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1322240c809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1528f4)) (leaf 0x1722dc4c839)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x10f18d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124898))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62744d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021e42c839) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x5b036)) (.fork (leaf 0x17a2c45682d) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x63e)) (leaf 0x17a2d45683d)) (.fork (leaf 0xea19422825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e234467891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(finish h)⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x173ee02a0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfe17c2b81f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3546689d)) (.fork (leaf 0x15a2744888d) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde1ac3384f) (leaf 0x123896))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde19c23827) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b22e44c889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e636c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d639471863)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e2344678cd)) (.fork (leaf 0x1e61ec39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c668cb)) (.fork (leaf 0x104169) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c23646a859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1548f8)) (leaf 0x1f22e45a839)) (.fork (leaf 0xd619431823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11018f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021c437831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844e891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f45682d) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da39462865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1101f7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x19a32c6284d)) (.fork (leaf 0xda1ac3282d) (leaf 0x121812))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da3946686d)) (.fork (leaf 0x1be2844f81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15226444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19416825)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14e8ec)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xfa1742681d) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x11e23445883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1a23346284d)) (.fork (leaf 0xe21b43284d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219c31847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15587a)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224447889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de37c6788f)) (.fork (leaf 0xee1d439833) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x19e31c61847)) (.fork (leaf 0xf21a433849) (leaf 0x11d88a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3646b857)) (.fork (leaf 0xf61cc3583b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11620c05803)) (.fork (leaf 0x1622b454831) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1021842f859) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac2782f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13e2744d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1b235469895)) (.fork (leaf 0x1021e43a869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x87)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2b7)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1d434865) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a29451825) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1706d929e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15a2444688b) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x18e31461883)) (.fork (leaf 0xde19c31847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1722644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc778df)) (.fork (leaf 0x1762b45588b) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x188f0a2ac)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1a22c448889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61dc39863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021f43d85d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 54 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x153876)) (leaf 0x1822e45a839)) (.fork (leaf 0xce19431843) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x10716f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f821) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1ec3983b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x72064)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca19422825) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d2394718a5)) (.fork (leaf 0x10f195) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x10e1a5) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b634c6585b)) (.fork (leaf 0x18624c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14f86e)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc217c2b84f) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b43282d) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc4f897) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1d22e454889) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x185703604)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe619c31843) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x202384688a1)) (.fork (leaf 0x16224446889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xea1cc31833) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17a2844e89b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x104a07) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12222408809)) (.fork (leaf 0x16e2d459893) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 60 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x152874)) (leaf 0x1722dc54839)) (.fork (leaf 0x10218428821) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x10e18d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x124818))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021e434839) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x5a034)) (.fork (leaf 0x17a2c45688d) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2bf)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x14227c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6989b)) (.fork (leaf 0x12622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(start h 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1736df2a0)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe15c2781f) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc2782f) (leaf 0x123816))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b22844c889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x18c7112ae)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda1a432845) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d6394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e61ec39863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b633c668cb)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1c23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 55 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x154878)) (leaf 0x1722d44c839)) (.fork (leaf 0xd619431843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be35c6789f)) (.fork (leaf 0x10d18f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de37c678c7)) (.fork (leaf 0x1021c437851) (leaf 0x12589a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744c821) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1ec3983b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394628a5)) (.fork (leaf 0x16e27c4c897) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x128820))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2e45b897) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16c6d129c)) (leaf 0x1ee2e45b837)) (.fork (leaf 0xc217c2d84f) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d89d)) (.fork (leaf 0x15623445883) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b42682d) (leaf 0xced96242))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10e1ed)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1161bf)) (.fork (leaf 0xde1a433847) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a452889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x184f022aa)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023846c8d1)) (.fork (leaf 0x1a224447889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61d439833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21e434867) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61ac2d83b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x14620c11803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 53 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1776e72a2)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1021842c851) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be344678c7)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a839) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45582d) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2bb)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1a432825) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc29833) (leaf 0x12789e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b63346588b)) (.fork (leaf 0x1d61ec3786b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1b23544c859)) (.fork (leaf 0x2022043c861) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 56 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(start h 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1508f0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfe17c2d81f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15a2744688b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3384f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023c4778d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c631c61883)) (.fork (leaf 0x1ce19c31847) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b22644a889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca19431825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x12e25449883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a85d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d459833) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17def42a6)) (leaf 0x1722d454839)) (.fork (leaf 0x1c619c32863) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4780f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c4784f)) (.fork (leaf 0x10c16f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17627c4d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2944682d) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16e2644b893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21b435865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x13224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf616c1d81b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x16f6d729e)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xbe16c2b84f) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3346288d)) (.fork (leaf 0x1da1b43284d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x117197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1568fc)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1c61cc33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1d639c728e3)) (.fork (leaf 0x16228448889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61d439853) (leaf 0x12681c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c629c51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21c434865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2744d88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43d875) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459833) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 54 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17a6ed2a4)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd619c32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be3446788f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x1762744d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba35462895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x6604c)) (.fork (leaf 0x1da2c45682d) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e234467851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0x120810))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e2844f897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 57 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x151872)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1be17c2b81f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2744888d) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x85)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b3)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xea1a432845) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61ec39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3783f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5589b)) (.fork (leaf 0xe619431843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11518f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c434831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe21a433829) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be3646b857)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2b44682d) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x108175) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1181f7)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac2682d) (leaf 0x121892))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1da3945686d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19226444809) (leaf 0x130830))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x17e2e45b837) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf662558c2109590f5e4c88a2d14010f464cd81cc879f237456d43cb854a0a021e4c56d17690f0e45189188777284c35986de876f0c3418381ca874f19bc5d843a3976611dc23f8071096e07521afc31706bd0e665da87d9072b2d14597439184161d743c88756870b0a04609827a86ef079c5d44373905e0db21b8cb3517690dbe5348a6b03990db64af895903b5067e2e1821d033e09da1b4c4310ae90d8e4e6836286cf0e3c1c881ca86cb0d2c4db836393a2076a1afc3110395024e049823086bb045c08c81d486ab2d5c5a2857086a316542b4434f8ad20d361c5838903950d2e5d889b302f226da1a4c97b13f90ce61b1836903a90cce82e906c85470a8c75a433185463aca197c2a31d610cb61518eae86570a8c756410182023722193c1011b8d0c160808dc4860704046e1430182023702120c2411b750bfe1208db885fb09046db42fb848236d217cc2411b65092e1258d9c85ef092c6cd42f584963662179c24b1b2d0bc61258d9485b7002c6c642d9852634d2168c2931a650b361498d3085970a4c69742c984b6344a136c26d1a050b1e1368d0084df09bc67a429584de33ca126cce5052a093466b42c5852a334a161cb9f0ee10afe5d18638857b2e7c31342bb85b222cc5d942b993f231e44fe42b7974e026415ac41b02110ace1c281ca856307f433289870cb50ab60868ba685473aa40008eaa850f207440f88211046076c4bb89791781098e0f18ba884c32e9c0848025021d093e5368a6f039900e65d7833f00720d1a125cd910416364a120cdaf1b6205a60b48ba88477367c5ff8da0845f372c6e6819b83362ea2080cdbd044636fa07acd7d1af6353c5fc400b801635dc6b3400b854603d41498d37051a34a41438d1904da3424080823b0482092c127822f001641ac8348c988017002c653422f845e32d2127c261197d092e1278ccc8483092c66e423b847633b2080c26319f503d6149828d04b609b41378d4b1a9a34e469d8d351a4a349c68d8d151a0633d4080824d0482335466b8cd1198a03d4661410199ca337c0808ba685470a4c146825b1ac2358c6a7829b1a8e34d46938d131a162f8c686429b9a9e34e45f88d3a852b0a5466081dd19850a561208cc4852734ac1108d2c851b096c1438d1684b70a34149825b049a09046738ce919c2335466b8cd1198a03cc661429384de33da146c26d1a090a1e143826f04c633e2143c26d1a0d09be677800319e109b667e81fd19fd098e11d825b19d508ee125823b19b5092e127824b1995093e130824f19790986130826320d2419c64b426380163292130c22f1965096e11d824d19b108ee125823b1991092e127824b1975093e127825b20ce419464a425b8016328a127c22f1961093611d8241198d08ee125823b1971092e125824d20ca418c649424d80163282125c22f195d090611d8cb70482092c830905f191d092e0058c9c848308bc655423b847609048319061192109060058c9e847732b4117cba11951002e5ce8c9a8013002461e800a845b002461d800a8457002461c800a844f002461b800a844b0024617800a800f002460c800a800b00145e88006844700145e78006844300145e68006800700145e58006800300045e48002841700045e3800283fb00045e2800283bb00045e1800283b72e8c5cf8bbc83ab2e845ce8bba839b2e7c5d18bb883972e745d08bb683932e5c00541af972a002a0d6cb93001506a65c8800a834f2e0400541a5962e002a0d1ca4900150686523800a83172914005417b91aa001a0bcc8d1000d05de44d800282eb225400141739126000a0b8c88f001505be445800a82db1e24003416b8f0e001a0aac7550005054e3a8800282a31d2c001414b8e92000a0a2c7470005050634e8006827f1a6c003413d8d32001a09dc697000d04e63488006826f196400141358ca2001a099c64f000d04c63268006825f192c00341158c92001a083c647000d041632180068207190400340ff8c1a000a07ec60b000503ee304800281ef181c00140f58c0a000a079c603000503c60038601000903be00385ff000903b600385fd000903ae00385f90009039600385f70009038e00185f50001038600185f30001037600185f10001036e00185ef0001032600185ed0001031600185eb000103062ef8008817f177400440bd8bb20022059c5d1001102c62e78008815f16b400440ad8b520022055c5a7001102a62d18008814f14e400440a588520022051c427001102861818004813f0c04002409d85fe0012046c2fd0009022e17d800481130be4002408785ea0012042c2f30009020e178800481030b24000407f8586000203ec2bf001101ee15d800880f30ae4004407782f2001203ac177000901c60ba800480df05bc002406d82da0012035c16b000901a60a0800080cf04fc000406581620012031c0af00090186056800480bf0294002405d8146001202dc0a10009016603f800080af01e4000404980e20012022c06f000901060368004807301ac002402f80d20012015c067000900a60328004804f018c002402580c20012011c05f000900860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2ed231bc819175918d640a8bac8c671fcc5d5462f8fe22eaa315c7f7175518a640b8bac8c4f204c5d64615800222722edca87176508b611685da8c1f26e45d8460d936a2ec2305c001059d182604d8ba30d15181e4db8bb08c0b000c32a460392422eba300c91f175d11de23b8bb28bff082c0a1433f867e2eba2a0c1dd005907a60f48ba8867b0cf45d7447f88fe2eca23ac475176511ee23d8bb288f311e45d9447d88fa2eca113c2270a8107960f28ba880e7000c03942c184161d5a11ac235175908de11b8bac846708cc5d64007800e0b0211cc23917590d1e1a38bae868b0d145d745fd95162eca2fdca8d176517e648c8bae8bef08b45c645f5923a2eba2f9cb35176917c65968bb48bdf1fbc5d545ed95062eca2f5cb371769178e5998bb48ad72cbc5da410b82162e9a084c109174d0bd62b58bb4859b07f432d40098012178a137c2f5059a361407a8d87174e359c6b58d5504de34e406a8d3a859b0b346b344579ed6115c7b645e9975619b45a2876d0fdd0c8650686b305710c6e18d83210395179e2cc81670525179606880cd0395178642e866d0dc5177e5d382ab009a0422087c10f174d177656f8c7715ad16062c08ce2859b0b346b7409f813e40c22ecc09f205d0e9e1d38d0e8a9f153c68f4341975e00ec02483408baf2eb404c82ab046117565d5866b0ba1174e48d8bae8ba32eac41087f286d73c6c1b58f1c8b9f088433589e70d3d173672988251ca9172e5d5881f0eca1fda2e4cf6b13a63db22dfc2a9083e042a2dccbaf067e02241a045af800a07522d6ce8f05523a322d5ce611cc6394c72a8e47182a38fa2d4cf1b12c23c722d3c81117590d0e1a18bae8b4b0bb425745a3975e0d1c5ea83428b432eb411c8231095a0174229405580aa2e9a2cecaef0a69165e5d58bb516661ff43f9453b86da14ec0ed458f81a6171414141eb83d62ea22c4cbb305ae12dc23d45858a46061427a44e38c36246216dc7910f2e0732168cb890c550aa61548ba68593087c10e81ca85371e643cd81cc852714a4271428d83ba183a12dcbaf11ba2bb4490424b97561fdc62e87f284831d843f7423b975a1dec40f88148227261c4c181cc82032e9c1568be7022503e64fd8c7f13ed002e11d8585020209041368dad04960b44164800b04b60a341498d8d1b1e0a6c07c8d3b1afa343436440f99a26349c16d8d391af6346c07c8ba685b734d46918d331a9235746b38d7285930b246a182db01ea3562168c2db01ea0b446ae8d750016363a2c2c22f1bad08ee6f48de70b0a08ec6ec458584da36a417f832705ef08bc6ea426d85ee16141668d7504da0b446af45859b160b346b78d66859b09b46ad8d59053609be1268d3e84db09341648d44849b0b342c2858904da09bc2c0824c8b130e9c68845858a9e34822c0cba719be0154670457f9d36001c74e457d9daa001476b457b9dc623ec7724575974e3e8420f8f9e88b315d422c8bb320062bf48004575975e4004289900288b3400424c9002813f1164816809f2055116622c8bb48adf4134116904e85b34154004905685a30b246a482d90a9e0a3469242c985a215bc1d382c88adf153c69143a79a162eac1d38d0c8ac73b241778ec6846308c45d6456197562d0c2acc76b0fdd15560ae81f103d5154e5d481f5008e0dda2a7cd1b013634722a5cd7b1afa1d0439d81da8a873c547948f2b1e363c747878c271e0d079e30b86de83c72ebc4738a130c322462035cba903c601ac0f3453f9426102a29ec1db0442075229dc8a9124114e6410881f06d914de000830f05aa0b3a29acadf18f62b62299c7f51755133e7f284cf1fcd14c64c686630cb5148646e851b95da2b721bec37d12c22eba28bcbab168a1fc2287c50f1062100228ac9b1176114463f68baa8a1f20d441c836c8a130dfc1ba81d48a0f3dac7b689e517610ace1c082b2813f15ec04f8bb28a0b15bc5da44f38756021c1d844e385da129226eca5914b6073204fcb55175501c65d7834700722ecc23f8477013e01c40ea44db91da23cc0e6405580aa2ea2229c4b709720752228c45308a2072a263cbb1136e31bc4dc44c593662ec2261ca851765130639e873f178112fe55d8ab7156a2ae40ed87370e722f0225ecfe5157a3f9a25dc9e113ce076a21bcad7097610dc56b44bb94ba2eca24cc50f15ee2eba241cbb30972053423d4481976612e40a6847c88e70a940c0838488db0b9425b846b895e300c2544469944e28c45e0446785ca0f041d644658e861d145e0445f8cc61b7a1e8c99d07a1117647081cc88b71ab44ce89f888b340ac8168b471761115e4eb89d503b511565338a65039911267028e1a822304445d343f793762ec20bcc3f702f21b72223cba903da300c1bb4445a02a089c80b443d981e09e2216c8db13fd026e04d8ba688573cfc7a942259f5608947d64427a06e109a086cba7054a0432214c4430ad108ae1159040884f08ac81f442591ca24620a8c17702a10fde09d83f703b5108e3b381da87ef2ebc1fb817b122d0fde09d83f688233f9425d8fe688172ebc48c8c75122d08ae81d822b2079101e46d83d68807085413b41ed83da2ea209ec13d02d6076a200c95b12ba2f021ffc13f03b505460a881cc82f32ebc09f836d03b605e448b43f782f2076a1f5c86307750d961b28bb087c726743f286ad0cb5) (ReplayFast.packedGroup 6 0x402c295900c8ebf1a042ba822b0d060bdc21383268eb312cc5df4757851211ca3aac82103b51d4e1508ba68ea30c7c18c82c88e9f2ebc310874d95ea1d2e2e98c6b0be91d2633282cc8e8f1d942f7473f89661464256416d898605b42fd427d84ee302413e473d975e2bb445787398bf204c4301473786c6076c454860e8e232ecc5768a4f0e21161627e85848e6b2ec44578b5309891cce50e86230e6319b443486de8e5f2eb42cc81670bad1cb65d380d305420422395cb5717611c465d987050e211ca62b4859517591c6642d871910ad1c9e5858ae515c108d611a8c01046d18de3bd86368e4b2c2c391cae715c11c860df8bfd03891c7e30c828c8e3b12fc382861d0c851c6e20980bb07e51c663c9878f03991c5e21a843303951c56538844f17691c4e5d8866516a61b665d888af0db11c465d985fb0bfa22ac3b481da8e1f14e41b6870d8ed218ba385ca5314aa0732384c8a50c291c1e42d879510ad14ee29d8bae82832ec433586330282181a380ca530e01050e10881428e0b2ae455d81da8e072d0c2b54701914e194237fc2eb0c1501a60a681c280cf01a403385688dfb05842ff46fb889a112c0e546f98376301c0de46f783e207d40ea46f581a6104c1f945358f2a2bd429a46f3807607d40e0459d8f2a1672378cbb51682295c2b5419d806606742a046ef86460c940e546ed917e1852375ca0f17610aee15d88b1175d1b6e7bd8f5f1e863d2a36ccbb11412131236bcfc71fb50cbe7dd8f97065d1a367b88f828d173d1c7b0467d9e8e3d6a33dcf211e6d19e61658f0a8ceb3bdc785457f9dee3c422bdc57f0af519ce72c8e6c8ce33964739466f85f2390a32fce2d1c85196e7168e4885e30bc470d46599bba37da016c02d1be116b66ee8df08afb158c33e8f728ac7158c33d8f5c8ac7158c33c8f488ac70cac33a8f3886570bf42d68f2285fb0b2c2be8f0c8597158c16582fd06563afa2b1c5631df10b2e31f82cb0ce63a1231fc53d0ce239ba29ec3010cde396a180c2f90cbe391217cc2f90cb638ba17cc2f10cb23872178c22f0602381a117c02d05f237ca016c2f1045e377a006c00f001a077402783b700590dd61bf896712e20dd429e463d948218fa2b7cb8b16f911665c5868c888b2e2c31e424d849a1a2a162c24d1ad60b142b78d8285e3093417884591ad9027e222809e8d0f111434346818d021a1a36acfe31fe51b4e7f08ff28d9b3f8c7f846c99fc23fc2361cfc11fa51b067e08fd08d7f3e3c1d346bd9ed23dfa35dcf671efd1ae67b48f7c8d6f3d9c7be46a99e7e3d52353cf411ea51a9678b8f2c8d473c6479646a19e2e3cba34fcf191e5d1a761968f02854739e4151469b9cf60a8a34cce511cc91a5e7278e648d2b394473346939c4638e2348ce251c75002e0058e128d1f002c708468b9ad60bc2126c68b049a3502345cd3d1aad0b6682282d8864f410c16c42ffa08a412217bd043209109b61368dfa858f09b46fc400b84da002c6fe426f858e3782136c68b05ee0c9c17f826f04da36aa345c2c71bc91a261638de285b3411c16c422ba07208aa04fd029013d1a1e813809e8bb340942ec4683a0461762222cfff08891a067fe84448b033fec2c045759ff216022a7cff70a9d0e9e7ce83a686633e6c19842259f3208942ba8fa4844b08947d8467d9eb219ee7a286799e6a19d678f85ad9e1215f62b18ef4865b3b1419643059d860c12181cec1060515ee75e82fc8ac70cac2bd857d1d76158c765457d8afa3b622bdc57b1dcd0a8e74582a285f73a2417d42f39d0e0bca2bfce8305950cae339832b0afe3a042d68e908aff15fc74f46739cd619c672b866f9c82197e715865b9c32196670183019bde0be61178dda85e33604162422f8ade08bc18082f91b4635fc178422f845e373a2b7cd6908b334f46a9429599a20a52199cccf05290b6619982d90ade414a16cc2d920b50cce19984590ade414222cc2d920b11116222901308b24022222c445203916062c0901108b2401a2c0c4452035153e2a7900f08b240122a7c44520310e9e1d385751f510e9e1128fb486630cc42ba8fa6866308947d9432f865e15d47d1432f844a3eba196c32d065e158c769432f8afa3b82196c57b1ddd0c16182832d0ac63b42196c57d1dbd0c162bd8eec86070c0c18285631d9d0c162be8edc860715ec77542fd85fa0c0c2b18ecc860715f476d42fd8af63ba2151c2a305fa16b474c42fd8afe3a9a17dc33105f616b474b42fb8afe3a92179c32f05e616b474a42f38afe3a8a165c32d059616b474942cb8afe3a82163c2c7060a09bc6d382fc858f08bc6e942c5858a0c0c17d82f31b490b161178dd0852b0b2c2a783a7058e0a5416285808caf1dbc5d546559f2a3e4c5078bb0883f107c5d3434f976a16441a74653976a16541a74143841606540b081428ca3000447588c11139193e57a83ce8b4b16442d24531841610d40a48142898307f429844bf956a2adc26084be859f000416a8433059d1936105819302c6050a22fc6ab08bd0f8e0fe83e28c972ba45848adc8c930aa4442438d976a0e341a843b3876230841d946478d8a1f4c1584645876a2f9c1d746438dc23124373457197561fdc62587f482fb088c25c815d03e205340be456d976a15c4616856c8ae72ed42b98c130ad919062b88bb48ad315a45da46398ae6))) (q (ReplayFast.packedGroup 6 0x72a1a0c5b9068207524a7cf791fda3e2c7ee8331129323447e649478cd2076a256c51f0959250636386c50399195e0848bed021517b65d986570bd924fe5b68b38927b0bbc322493b876230741d7492192422eca49bc099076124ce04c8ba692630ef45df492b90ba19b436f492990c2248e00181d49243176c62d85fa923f000c1e081d4923b00f40de44a582c6129248dc9e103b524665a285ee83db2ea4023829d03d907a65d481e917b607aa470ca1313f11c264708708922f008c08049158556098a1f5c62307d5244e0a781c0921b0ab402d8108829f053c32b8bb292170d4413084f303a924267838f251e4e1f3e2d48ef30ce91ce6301873902f6076a10bc7cf042e2eb2483cb6b0be10d465d38117011e043a107cbb5042a0d42103cdff1c02081c10781d4920702641d5490191b6284c4fd48ff823604745df415982b217fa47ec0a103a923d67ea86c90d0208ac7ee8fed0aea1a0c213887891e700d443dc18d037920e62e286f0901b088c0ed477197622d14421475f976220e430643338ebe0ccc406475f97660ccc7ef86d511321d7a32ac3330caa21ec7958f3d1e4a1dc2137c7631bda2ea46ec81f904de37d4704478d86661e32478c3330ebd1afe32a86be865f21ec32a832e8a9f0ccc2a742258caa0892344c7630d1115ee3c5857a85971d8c3c5829505963c42181c78b060514f63b182950a7a39ca182c78b06091a763c5869c858f1d8c16348d78ec609ba136c76304d90bf63b1878b052a0bf233cc2950ec61e2c33c466f8ec60a5433743018ec60a541804563852a1e2c3b1856286570a543b1878b06563cda016c2950ec600b231fc763052a18fa46ac2950ec614f473642f18ec60a54178422f8ec60a5411740f58ec60a5407a42f98ec60a5417c8e488d27002c349469180161a42340c3330d01027e199809e8d0f0ccc3434581866616022bac3330ae91b0e43d86c28d8321ec36043318caa0cc21d3c6551f220e9a469c87b1f79234643d8fbe919f1aac35781cc919b28942fb42bb85762ec2465c6ab0d5e093a464c1650bfd23160e582b311870bac1d548c18326065c0e548bd84fe2fdc14048b99762073445588a3098922d63ea87cd175a0a7c4458bf704fd20ee2d58e271c6120de41d883703b522ce5d587c71042092a3d5c8c10f5522c63068c6b0c0d22ae4c5898d0399229628f816304c522865d380bb021d0dd678d83751e3920f6506883c913f0c3c18a81ca913b2eb42cc81670465226e14f827e91333fb47f784bd1faa3f6244bc2950ec637b41784895941a1ac44fc4893945a280a448c8e7111f28244fc488d97520a7c0b381ea91171f343ea8bad042e0a7c140488986d63c3c7788efa910b0ccc7ef880b0daa1a1c2ba888384562206341842710f1169e3138c630b4d21fe14d8ad68f9f1f3c5d5452f8a4614bc472868f95da2b82005c7630d1e002c0fc8dea80170b1c005487b9f6e1c547dc47639b3e1d8c6cf814f1b411d8e5d986571b410cce3b18ba8852b21ec14a8625066521ee5d7833300860a523c5c78b176121e682582d88e6f1cdc5d8487781720a943c7486d894a12a4060875886e32ed45b58a6306e114760c7851d09e921964f3851490c32b2456381da8a5714ac28f8ada80d307c4034475781721d5a427cb6b14c62ce2426c04d174d212e176840f07690e460e684550efa0e42424c0310a81211e5da8b6d0bc51b8662386e0908b2ebc4ba8ae70c05210e5d882bb107b19b4262483998920fda41ac82f188e1c32419c51f09e920c65d786010c06189441481bc8f5f2ebc5d987af15da1cf4408470d9756207c386482f9756207c3b48532905b231c559482995fa20a2415cbaf15ee174a414c499176512ae433886f080108a62558229095d209e5d48051175214a40b3819704c5206e438818104f505ae2f7816b0c651d1e5d588690e8d2066174860a902f288c5d84135806a1502098c13502621b7240ac2a5174d204e25284ad05ca01dc0ea47719e763d447b1877090232ebc1b681db1156180a3c4c7890c051e5e5d7895f0f2d1dce14f8772901b3f7c36a875f101710447f64803913e1852400cfd91fd108066ff82011c011ffe0ae84b907b11fde729882b1ca91fd66f685ac8fe72eac410866b04990b163ac846a849b2eac3178c590c6503d612680f505891fc677d8f0e8fdf06043f347ed9fca2b247f341f99bfe07e470047e99ed60f1c7b647e783aa1bdc01b87208fcb12a460f84ac8fc72e9c04c81088fbb093c2b547c58b3616442f147c39c5238c23e0c0310e411d3e4af874e8f7b29b43d547bb9ca620b472a44bb9ed612ec7b647b3920213123d8caf515b104ee1fb813b09891ebe5d98a57115e2bb40b647ad85d612923d5c8a30c29161e2958ba8863f161c25a84a886330c7c18c81ca8f4b084410981ca8f430a6413d4797975e1884581874a8f271d740e6478f8512060413d478d9faa10443648fdd1fda1d7a3c5ceb705763ae23acc4b50eb11dc635e86db0d7e3e2c36083310ee11e0640e87808f13310c3004637975a207c31b425b975e22bc12d478785d611aa3c1c783174d089e293800883ff07fc11347858a322efa3c1c2a502111e064118bc08eff3d8c7bc4777854a1dce0cc827688070a8420147718d923efc3af876f9f9a1db67ee8fec8ecf231c58889548ec7) (q (ReplayFast.packedGroup 6 0xf044f0880c920716644814b07829e1442284cf1b0a123c72582c6b501a62e9a581cf290a863c6c78e89711df6259c2dc8b0185e639747384aff9e362bf64588f1c95f70f1c1d946058c0a076a03ac07503a92be60a4889e95bb2b742f84af7829e06f2523c57f148d20f641e8bb094a71744529404f80aa013c4a84ae3976219b4571416582ca14c2179ca9105e515ee548857a85f72a4417d469b95221a6a151ca9105450bf654882fc8cf32a4433c432b95220caa572c05512a12b8e5d88b4509892b7663285ea901b20340ea45139052144c5d74aa785ba182a49fcb1115c1150614f827681a30344026854088b7284c22d8aa713f101664c8893e80af015c02c83aa95ab0ed402f83aa8edf16442cd85f28d4f3bec78a85430d3e3cf43538f4f0d6e3d8c35f8f790d92288c3b788f0872b2ed44c2839495a32e9c029878290f33d2c7b286bd0d7e1b24340822b10f2109c34185751fda3f744a48a231ef21b6c567c5c91ead1f0e73085ab0b9a1f0a566ca5b0b392b2e5d3805302012b2600184528c432ebc1b6853b0c421d2a264c4c9099607524b8cf1b12e23c72563ce5f1c4e197a561cfc31f9124a626589288a0314044148bae9583282446d8a00957f122c7ea4abd829e11da55bcba710e209e255acbab0cca1f6c2f7442d941210b24a3c947176124a6264892880db2eb4150823700da08c24a3c94706c9273643885ee8ebf2ec44e6875e95670a841184ab1813618d2216ca2d08592abe2868bb2955b1f643ed81cc954f1ac41274aa391ca223a550c6c505351d4e3a9827c909f1f344274a9d91de0f5a54dc09908260eaa524cbb514ae2922549cbad16be208c31a4a919cfe21c473e426d84da37b46fa4a8d9e663cc44c48bb095171abc38f4a8997561f545a2866d029e21742f74a878d5a0ac209bc13702a60732542ca5717652a0e0fb81f3177d29ee33182cc94f32f044118b4b0c6529de5708c6115ad29ce2e38199050529c65d58b450f9a0932253cba708260982149c2930a520bb461884a694d70b244f485fe94c33de4511894894bf376432c8e091c1607e46f585ac887b031c144843d04f520de089883694bb26bc41b8bb094a705ac0ed4a519eea3ddc2e48f570cf929364c28bb08ebf22b43af43f987f22efa525cfe90b0129264c28698948f3c941b5890884f309e45f9827e8d332d04361444f8b22113c14946958d321a547298e551c9638fc60a8e3c91a309dc35a470f9412261450146c3976a15ac63485ea805f2ecc23d81c3037a00bc22946c18e1e2eaa1d3c3a70d850c0e1d386c085e70bcc18142c7858e3832136c26d1c1d1b0e46886c2865b23447e74225844a3dc47c44305860a1e2c1968f04945f0c1478048d3860a3bfa112c22511a50cc67c68330942f035c50b49f181aa2e9a4ccc0d5174d21c65d58870903303545d34615802a2062070c0e10c2905060a08baa91b3106c5d348a5943a28ba315c62b175520d64bf89f090370e0c4cc47ab91b21eaa0cac19511491f5e41a8baa8f7b217440d472991c61ef21c8c7d5176a1f5c3e38728833b0c5c0ce40e381c60e42424c04d109122c64b3850912e22032428c8b1176119763e5865d0cee0b323a5c74b175d0e06219838105d614da380c9830e01066e10b819b10a209da32cc6890cb12916331868507c5169e2d38bac94870a845d64a4191f223dc0e64a3f96d217aa51ec8af15da17e251dc45b049d28de5a285e2946b1f542b54a33976a170c17a4a2f8cda26f2515c61f0c0128a6228860a937b22bc5a989bc944b1d742f74561975619b4434856094473e2c1984399976a29bc1cc4a1f832e014602885409437034c06a834890331bec40c4847908e2ed250ccbaf15ea188c2fc484792fe2d143e68846940f25fc5034a1781b2072a508c7610581283e5a885f6940f093c4f8462b8eb6207c31549f1968a1f3449f49ed8b8a263a4f5c391039927a621f8441039514465d585110bdd1846308828c8723037406487c907210d26506834893cb032c06781ca93bf2e9c0878bdb02211afe35f86c0909302dc0c1884886fb0de41be8bbe845f08bc178844903f237aa4ebca0d13f927567ba89d391a63e1c11249cf95823f9a4e1c123174d04365d38053021908d611a8bac93831b8c61f86e4937735f46bd8123174d22665d98fc31f923f7c36a8681045621e42138683113215d24dccb4d0bed26de477898e86fb3c6c1be8f1c8c2b1374453861486f33c7478d8379136b16a45d749b39e36309c78e468d8d1a0cba4d8c39f1ead22067e58fdf110a1b547e186810dae08ac7f78880935f26245d848e781f22ec2440c57511011176473845c935b3f147e44641976a0bd461586408d8f1b1c362845493571e645338ad69353283450149a791ba20a4570499d838a2f640e1472b8e562eaa4b4cba70542043a330c6ad0cc21f2c4b4499b831206340e5451198c614424cccbb113120c824cbc09d03a926565d68e3d0b9a391c72e49938aea1dbe468876e8aab15545d448e180c60eca35ac6b511c1263e5008c5313ed20f65a2883c92f320f45d84977975621a42e5496d931e264c0e6496993261a1416645ab9cc616ac71e8e46911f2614447495b883e09823ddc7f70f76076a4acc985106f28344fc45b99ca620dc72a420d851206fa104c209041a2efa05ac0b5016e) (ReplayFast.packedGroup 6 0x40842f64c259eae3d445ec4c239f923d7c4ea4c219ce20bca60fc4491c66391a47ec3b515aa23f25eccf630d7a1b6c35f8a230d9225242f6cfdd1fda15d42f64aad976a2ab41ca460b825a2efa2c1c0990bbd0d161a28bae85cf0b9c30540ad8b0602b41da4347949e1a3a1a2c34717b20d1260ec51315c1081e6ec8f7514a21fa45e6867b040e19d431fc63f0af51db606680950211136636489490eda23c226bc4d709b207523a5c36d0e95306630f85d2982f293c588868e8a4314845d94c158a3e2ea20aacfe502aa3f9a608c6d71fd12d8e7a68f5f1e862942508c77d1421067604789de816f013405b819c8ef329943d5475b8c6618bc4388b628e231c445d942c18eb61de41604c0f84321bf2388cb530e211116222862c98171d942b84c09968a213a602c38307f6031c1f94c018132195a5ffc94113f12fee50488e514052d465a88b4b17812fe65d988af15da2d4c261436b8cf20bf433d836b1de12fd633a867a97e702e45d34ae595ca04025f8c38307f61bd25f7c7c90f9607325f6cbaf07f60cfa5f5c657174d28d65da8b45146915665d58b530ab12fa672982491ca9290e10b87cd148609da099c1330db91d1e5318b45109e2eb420182a1072a085c13b4563975621a43a3814103b50a5614a85631eae17243464be79482256245bcab31759200e45b880297cb0e0c1fd871a9717261415c47df88fe11ec3958b8a8a2b22bc28a46858fbe1a125f1c09b0e9129761c18a5c97c323fc0804bdf8ed614425eec0d308052f6e5d581cd17521f243b089cd08e52f5e3598403174d027608a86e2810b021404e4bd58cda09065a9824089bf137c5d444eb976a164437f84e5859215a226fc4e709ca137c27484eb106529ee50686de8d0b1a1453d46ed914e29643764bd1914e1bb239ac66d0e692f3e3f481d5179b3dac1e08f6c971325ec5c44bcb86da096a5e4c4691405247e7b58f6d0fd2247c25d409d813a0eb259bc8af098922b65d988ad166d251e3af894690cb19a44324b3b8b3e164c2f546118c620a6c30881cc87eb2ebc1fa8b3a8e971d2c30f853a8fbb1ab43ee4bc78696294a5e2cb4517552f0e1f187dc977b21bc4338bc097771f345b585e29173287445c4bb98fb21f6c45c4bb78cf219ea5d2c3bd10a12e8e7b583bd1ed92e8608286dc96c7053c0e14b4f8d622b0e30c86de95232d4c3eb4297850a0a5c13f4a8d914e25e2440c96703b521e6142829704f51e864bd8a2d13fd1e3614287a08f17208440f878112ca076a341c683084d1d8e2bb8579177d1a9e3058057039515f65468b630d4d0cce5b18878845f2d8c19683330f1a2b0a06acb4f01aa08ba197cb6311010a5654680d5169e2a44197878b052a1d8c2be8f8291332d8c44c48f596c623d25cfcb63066522165b188848cab2a345b18654912f2d3c06a8896973b2d8c3c648f196c623c233dca8d0cf50b2e5a780d515220b2a29ec0d5169e14f2354ca8d0d5110ae546842a8cf303545a786788cdf03545a7866e860303545a783008ac72a345a780d51522158a195c0d5151a2d3c195402d81aa00b231fc0d5169e18fa46ac0d5169e2352178c0d5169e0bc207ac0d501e911265a7844885f32d3c06a82f88d272d3c349400b969e002c7118e3a84572d8c115442796c6109a5cdca8d1e752e665a78e20972f2d3c70f4b95951a3cf25c9ca1d0c4a1b7a39aca1d0e692e264778b88902f19b442e8643022a1b7a321cbaf10ba178440b8642957b092c55e450f976a15dc2c18638880311fc242863886e7143c1b98400972305ac1b24b5986962d6209ec34b02791d5640f8754971f283435989f8801b00d400648178086205c19f4abd8c6615c43958abc971b00d40684b8b829e17ba5c4ca0d0d66224a441c6b310ad218642e8a0d0d6604f2054c477015211ea17ecb4f151a035417e867b16de0caa2f6cb630d0e220a0aac4c9044221820a5c14b02aa130a2edc14f0bb632242f6491d95da2ebc2898aef12392e1e5da89850de12e1632f8b838ce20bca5c0c03d16f52dfe2898ad896fb2ed45a18a3496f705245bbc50d037901063e38706804b00940208446808b018c0228996883310640044b73976a261451b47ef85122bb44148bb300d21fba5b7c9b31e0d2d8e819859b20691a465a78e210d2116ae72685aa96c32e9c229890d0812105c3ac47eb96b21b9e3718c410dcd09264128249175904f63f585e10dbe045409e4b5f830e2ea23c9c6170f252d662f7813d0c651bf60a486fc96af2ec44bd8a0d0c0d2d565d888a9163d2d3e70a82171c2d20ee5d68e3f1c9620ea58bcbb5162e15a25a6c12902152d2602081d4968f25247ee4b3b80860cfa59bcbb3157217ea59ac6730af52cce15089e504f92cc645d89508ee7171c3b94b2f9ca6091472a4b2d818e0604144888a96530a84069827c964f1bdc0a681c0964b16542eb477381a61dca58acb1501ab34e469d80d5174d2b1e7198e47158d2ace04c8ab29647234c7894b1f976228743368514963b238c47481cc9637072c04b83aa96332ecc57685fa962f30cc28247d38fa21f4c0e6460d9762145463f860c962b03d46b3464d976228241fb44a58df60bb425243f98df61932160c799058100a615d883c804700a4011834287eb0fd41fc4a3b912a28ea57dc08f15f521ee018887a961b2d143e687c4901b)))) (q (q (ReplayFast.packedGroup 6 0x2e9a104c0c1042a127c250848b092a16445d58587041228245d382a109d623941a38a0117fa107c2a2890289d70d5413e8c51019e0d3c0c485ff0a62053c5d98aed115e293c26142098182085425084950b222eac5d382a1156613ac0608215094216445d38ab3175e127c24584950b0e02fc10444eb86aa09f44cc80cf0cda28345c5834f031232ec2ff40c1893e16440608383174e034c27585c50c8a122c24a8bab0cda28743658bb317fa1cac30383bd17521464293818110f21d8a3a3c3bd076913ae5d780c10b8a0e0c24f84950b222eac5d380d3182e31a43a38569043a227c2758b8d1751035e2e283830b2215a410e821f01ae227c09a84ea8183122c24a858701822eb454f4bfd97fa2eca54fc8ef153e225406ec0dd188d1b2e39a8baa86fb3d5c48f83751ef23c945118b9b12923d2c6118b9e840f06fc4898c9081832e9c0608757175103065d68bab181240846ec88d704da1a445cc8e271c6a1a5473482a31c7a392c2e68e611cea0bec1828d6701ea297c5cb8e31132a39c41798a2f197a3c1c789869f1c8e3bcc5818b950d523bec78788ef19722e9c7c0848b092a3d5c2c38ff51a9e19b45068895191e03544fc8b5f17362664356878d1ea211547b18ae10d7a1b6c2898a23074e32fc5d98fc508f611fc4a48f43029e1cac2bb8579173e3d2c2888fc91ebe21c436589d3185a09ec6be8deb01820df41034cbf975619b45a98701191132f62948ba897fb11fc5fe8478997709e40a78c90801b033c0064cb9975a122c24a8587197231cc54f86ac99732eb405f8ba7093e128424584950b0e2ebc1044a9f91de28245008a310ef20d1c6398a05175619b444a8c8f08aa073409b89a71942051423f872b0c5d28165028a27140108264778c130b662eac3368a0d112a263c64789f9083e2d7c4f886ad08aa2b842898cb90b2231644778bab00022a7c38081cb176611ec241847f006a053c39585450aee1444303864515aa21c41de83c104121c8265cc1cd026e2ea40a2847310e21f7c5a985ee841308240ea4a9f8a6217fc5d98b53114e038454f85da996f2e9c04c8c0100aa32da4f3c66b13ce214265bc3ab12160bbc111836d12a132d6285857919690a0e1528282996b0ff4148822c99670d74087460b9af604ae095860a996316a47924caf8e562d62656cae714f132ae5d58373095618ca652c5c50ad62d145da4a8f95da22bc3b08a8e97772ed45a28bba8e8b05140e64743975619b43a1874514f329e45d54b33976a0e0c58b42b7856e2e9a0b0c215166605846524ca98b9a38fa653caed149e2b7a649cc930af5329606580cf13ca05245354ca388e609e410e89e499432b843928af10f01195e32b8ba6980330045d3459f90e226720efcb45175a2ea40ef82150b8a2ca45d341df8ad617ac10b859f174e104c04c8ab303be1cb2607c8ef175a25644c78ba71332107c04c8ab303be1e0a304c17f181d0f4e5d7850d176a1acc506821507a62c5a09cc1390c11327e5da82150b8a2c5a32bc0990556195a64ecf071e1d326e5118949110932664778a16992f0a245af8841160e2472602c40f061230121e9cbaf07da0f4c5f6833f00861b7a15fc055057d32561428282841b031c01e878f039e08324b5cf1b12d63c72649cc3d0ce532464388510991f283456b89f9112a1ab422a4c8993321ab43588bda94231f24508447588f630cc23a4a4793d214da06acdd9148e32242bd80ed01de19cc2a580d50cbd32265d78dd9148e3c942bd8f1b1e3a19cc458865f13760352440cf1b1e3a25c44404a479de6291c5d74c4d81ee1b7a04ec09d0dbd2dde6ec8ba91bda07e462649b385122dda484cb9b13662422643cf0f18ad31ae38a8c6a990301341594be197c22e9a63dc58714ae23743474c778dee2a0c2028ad498eb13745704c73941223944fc4c178826305a638cf6b1eda0f161de83c5177d30ae78385a918552dde01e8b76890b121c24284b911f923ce28688f298df1c54635c4310d1e2eca62fc41318bd31a60c681890566316c4cd4c639ef23d2c5118f5f074e2754117480f9cea0bea404c809101e178a630c18d03122c6a62fc5910926316437d4bed975e00f45f648c38b22072c1a688c280932b54024899698bb38245cb4a1795b6322456b40d781ae285c62dc89f0dfd2c6e1598b1a8d332ed452b86988c2b0edc30a43339f863d5c7b186bd0d7e2ecc7a586db1ebe288c7e1833312923f947f387ed1132132c48f89d498b30e2c60b43ad811e0f1c1d64615869a18540e54c579e4a2e6a62acbb5168a1f6c2b54c53807a083215bc2ab056d31464cc8aa2989f2e9c3f3835d0339168e47f89de86b328244a082b886a70d4c1ac85a2989b16b42244c49807e00f42fc4c478d5a20da622c7cb0561310e7b58f6d179e0f141de8208982f02541d5474b943a1d2a57ec8dd182d135e26b8fe68afb3c4c34f842b1de63d5c77d857d1e1e3dac7b6865513ce3c6c789869f08563bcc5d78f571df615f478787e915fa1952613cf5706ea247c79486b7172a1afc7a786c91ec6309a61fc4491c6530f6224865e9877274c7ba880d9ed63db43f4880c98733bf4787480d93ce203261bc65f166930c67928b9b1e952cde5a08b36963322bc58c4c2d93f230b2617ca0d057230b65d389f108e530ae7878654984f253c47845ed9292) (q (ReplayFast.packedGroup 6 0x19b41c18591175e161c3598a0d0dc61b7c021811501c204545068bab10ba19b45a987c716b103865d688ef19322e9c3cd8a9b057a0bbc31680e108b20a6c09c864684131d6410443ad8e2a10c451a411d9c4e2eac33d82fd1e363c744b889670b71030608e80c083130a240c48b80846700e419040c1976610c43b183a2815b32a472e4039807216640568bab018208cc5d483ad174e034c04c84131652177c1f1423381822eac33680390b3202b45da8b45175206041d68bf7174e026420985df07c60a7c140872f10e208ca1f1c213042223121d6cbb5168a12ac5d382170f9a1cba060c039015a0302119cbb517561f342f188070c65077e5d48ded03f20bf2024c049076903065d78bab0cda16645da8b45141a03041198bb50732161c5c38a570fb6290450b81df141a256444a8137114e2b8a119cbb30a1a0f8c0ef8ba70e2a034c04c82a10826120c4b484a70c0e119c0ea83ad00c2127411943e3941a2ed42cc8b450572101410b8c0f175103065d58bb5073228343368599168a20243e68a490d860f8c5e185e3080a2ecc38a8a4103ba22544038a030a1a0e0428b841f0f4a053c23d848709122c6c63085308073030401c8bad015a15122dbcaf110de23322a2c8dd143a2eac3368bb5168a1f342f18b05174e2ea443b82a50f7a2d3c3198805178512ae5da8aa3080b1ac43ee427f8512060423687e6808b0114226835c818309fc1f380c081ab16240ea40c19bb2235c13686911732389c71a86951cd20a8c5d58bad0b9a38f47258e611cea0bec18280390b52030477888d30d4602b45da87cd04fe20e45d984111f8a2eec80f8f571fea359c07a8a5f172e38c44ca8e7105e63bec2a18b950d5203542948ba881ab3c1c7878f2517363d447b186bd0db60c0c47a894906622d8c33d86750af619cc5bb865e818310140568bb517562eb43e6827f107203045d9850d09060e0401c88dd0cda16dc05f8b450bc62d9c5ae8b0d1776161c1f683df174e2ea46018181054a2e3406a82ef090e11ec3ef81490956072c4a880550ed9128644f8134889b0b9432244058a522ea213fc03917562eb40568bb50f9a2d1450488e50ad628ea01ccbab015a030413f8bad175e2ed45868b450cda10146148039015a29245d640399766143424183cd07ca283419f80390c0e2e9c01a82b30292162423d81d5090e0eb2202cbab015a030413f8bad080a02b45248bac880b2ebc5d9850d09062eac3368bb5168a1f345868a0d174e104c202848705ca11ec0a785170696181c3aa8afb124510160698413175e2ecc28684830702191460b8ad518d2008c0a48589005e07544388003178d09fe5d68bb50f9a0e545da8a0d11de28ea12ac2e503a90356236850d15aa0c7c63b81d50de600ec0a789cd037d008e5d781cb113e00d409a83430046265a060c0ad176a2eb45d58b450f9a1c542b540ad81aa02b42e2821516522e9a056c27f01aa09545d685c5018216445d585870cda11345d380d30a8a085c5d485190a4e0604239887910e20a2c2028b450aa202b424384a117f902b6209838308d61914056893110a110160c085270a3228745d5866d11ba0e0c2c885870ae61cac0b586330baa14e420282ef090e254402a80d704b61d2c28987de8a8b09f41528ba8880b19b41c185730e561cd45d98763080a1d1c42844938ae61cac262444d975610c439a8bb284ff03541c18baf174e09fc226821d043e31a444f86ff05922e345d4444d81aa17145d380d304fa0a945d4427f975e03541c185910926112c2268ba7182e317c4cd889f171a2ea212ac529175108263b18bfc81ab035410a820904aa28244728a01083e31cc4cc8ba7013225a4150895b0b0e31bc05f82150b222eac3368ba90a32300c0c084730bbe1cbc11e82850bfe01845d984530dfa2ff41a6872b0ec62e941d94255974e0a8413e899918e5082606a8215018216445d58baf1752300c0c0829f11de09fc477829f042a16445d380990e5e08f450689ed185a17fc20f82551766277c13084310a1a11b4030820884ff150413f899910e219b450689ff174e107c04c872f0196033c46186fb11920d5458342098906075206ac0d5175214a42d48dd911ae09b43488b991c4e38d434a8e6905462eac5d685cd1c7a392c7308e7505f60c1478386a504de2e5c71889951ce20bcc5178f131e522e54354854511ca28247c080c11faa161c7fa8a05140219b46178d67146221c407a8b770cbe19cc2bd8efd1e1e32c45cd820920422d1422d87cd194218ca2a7cd7d025235ea2a2c0d50e6a2eaa250c8e514ae1a3a213d0211e8615f206ac0c10a8a3c1c06a8ba70eae2ea206acdd911ae09b43488b991c4e38d434a8e6905462eac5d685cd1c7a392c7308e7505f60c1477988d31e261a7c4778baf1f023f547ab8ff51a9e2c545d38d6714be2e5c71889951c8e39c458182f3172a3bec3548f0f01aa2e6c7a88f630d7a1b6c51183a7175237b45bb81f90cbe19cc2bd867506562d8c4e9832d1fba1b542508bb31f8a10447e48fed1fb215d47f4809f0a9e08ac2ec82ff084e0b62250cbab16a6283433684a086570cac33d8d7d1af626ec78d8f1d0e7622c22ffcbab16a6283433684a193f2128464445458a522ea2275c41b18b112865a988a712f108265d98fc508223092060c0c104120e0c24f85911536) (ReplayFast.packedGroup 6 0x1c6150821504f9011651688ef13d900e64378a0e806f28244728a0080471714011402f949e2eca011c2151651001e5d580390466008c0178007176a28d463d8b450faa1f1438a8a63176600dc6148ba90a32149c2368ba70176011424184b902fa142c5fe846b01560e842d14045974e0d744ef808f03aa011c08081d705121f9a01bc0230072001c5da8c7b17662eac51a8a6314da1c543ea8b450f8a00bc119858717521464293846d11ba00dc2438bfd174e02ec2098ba717660a240c082a5189e0d44241817d0fde142c0558adb11fe0a6c42a8be313bd00de5d48007176a2eac01c8a3514c61c540118c7b17661f545a287c508da00bc119846b006e008c01c8007176a31ec5d98ba9175628d453187d5168a1f1438a802f046601cc05980b108ee2a2201bcba700e6104c28583fd05222b54242822d0dee00dc23081ba800f08cc01c8bab000e1f1c5d68ba9180604e2003c023005e08cc1c185911756161c5d380bb0826001c5a28ba90a522374022809905560ecc4f38cb6808b08cc017807117662eac01c8023070601140038ba90146300c5d38bb3070616442d8855f0a92175c5fe8c09090e01ca051ccb511ba149c28c8ba7082602ec2c88bad181201cc17784870e522ff42bb88ff13be026c04780a30c8e0a6a051c52b0a26120c13f40079bb2235c13686911732389c71a86951ace03d452f8b971c6216ac34d8233174e104c01780bb00e23f145d9803900460e0c022859117563d5c7fa90211752146429485271e0e16a40e285270a322e9c20980bb17660e0c02285910b62001c54d8099090e028c4ef40078b62149c6018519174e104c05d8bb3070601142c881cf175a16c429488dd0a4e14645d3841301762ecc1c180450b222eac2c3848b093e1de45fe83ab0aee026c47f80070bba2aac5548aa50c6a169c29c82a915c9073e039848705d62ff42bb854711fe277c04a83ed1092072c0bf8530838b32d428788ff1e86277c04c808f175a38f44ca85cd1cee0bec18286a508562ddc32f867105e628bc7898f29172a3d3c7b186bd039e0e0c2c88bab174e02ec2098cb50a32149c022850f11fe277c04c8bad013618e446e8587093e1de400381c5055221f408080550a5223742c385dd0a562aac5548aa515e22a4c4a883730c6907160e28ad6839f01cc1cd8f6b1ef20c0c5ce894906623dd47af8f4b17363c947878efb1de21434241827e838b2aac55285a681472ff42bb88fe80e711b42938c030a322e9c20980bb0c8a0c7c2548c7711fe121401b804700e60404051829d10d9001e2bb88ff0706104c1d5809b0e5619145d5829b0cca0b34428883f07820ef43198c770ec62094147829d000d06a648287b28283070c5e981c0827b09bc5cb40e194be2e5a06acf27173501c601c80231756161c5a988e50db2199450b8aed0f321e6c58e8c74808b161c38a843117662bb44728ae0805f008c01c8bab0cda217450e80d5175600e41198023008a2ecc1d68a1d10ba19b42c8802f042e1f543e8856d0e56131445187d3119e2b0a017c07104662eac01c8023008a2ecc1d6885d005e2e9c1c18591143a2eac3368a9b090e23745fe87df0e56144c0b581410e9500be5d580390046287442e866d005e2d142f7863306962182017c039004608cc0228bad174e01c420983830b222eac5d983ad143a217433685c5092615cc2b488e511521cac12982670bde2144529814f15f6187c098882b005d03565da8a35168a1f5446585ef027a18ca038c591175600e41198023008a2ecc1d68a1d10ba19b403882170faa1f442b6872b098a228c48888cf0dbd01c601c8233004601145d58bb3075a14341c1859110ba19b43ef8abd090e01c424383830b222ecc50e866d174e104c322848500061d5445489e10c1d01c65d68a9b174d011639a8baa80472ebc01c8071046600e45d580e117660eb4011804480e32ed45d58a3514ae1c545d9850d09061f545a285e314c629b43e283990cda21744658a89157a17bc0b585890586069c3ba856f00e2215c2cb81a916f101c65af829b17521bcc3a481d5013620141248bad053e2272022cbaf176614345f683fb007a0cf424183830b22031c5d38045175201c40ec81d7020101c601e8bb30a1a2e9c05d841300e2073c0e08149113e305c04a82e500ad01c65d3841301762ecc286890b06a2025444f81490de6035202bc35d13bd008e5d780e117662eac01c83ad04660e0c2c8866d10ba008c0e287d507a5008e5d5803910ba19b40708baf176614341d6848304660e041c18591175a1f1c3ef80a7090e12245d485270302015c0118070838b2eac42e866d176614341c185910fbe121c54d8ba680472ebc28683dd174e23f41da8ad5182e1bcc0a4802280e32ecc25a8baf0a1a120c1c1859117521acc5068ba70dbe104c1fa88fd03e607b202bcbaf176614345d5866d10ba1f7c24183830b2201c41ed88fd00ae0712038cbb3175e14342c88bab1032190c42e866d070628341f083d5102e32bc56a8070838b2be437940e1846607145d480e1180604e20e2cbad01c303845d780390b0e32645d48b5f11de00f41198bab16a60a24420866d0a22325c0a78ae1038a1c5452b81d101ad08662e28c0481c308cc0708038827316441c18ba715360bac2098099164a086410d85e50bbe2312070cbab10ba))) (q (q (ReplayFast.packedGroup 6 0x3dac7b68bcf078a0a14034465598ae3d5c36d8a23176a16445d5902117663f1420884310a1a2c5c4a486551e86120c2008217173e2afc1be8f4b1f920cf440f8f5f13a6053c7ba87750c5d05165d788e5175631fc5278b530e7a2bb445785f901ee044c3e48145151e2ae438287550cd618ba308c0d308e515f63eb861086f33c1c2a18f150d3e12ac7ab8c2b1e8615f20cdc849000e28b44778bad0e962ecc5d5884708621d241bc819b042e16220cdc849000e17247348ba903f2376458a865918ba2eb471e88d704da38dc72587c3101e2eac7138e31132a3084517800b0d2a0c142948f071e261a7c723819b1de22c0c2558baf0b523bec7878c5709521ae43a58fc5176623bc51683790ade3de41818f431e9640847fa866d0cc21d145ce894906623dd434587db16ee0b623a2cbb31756211c218848b118e1d9c3bc8bfd129614e439580fd0e8a18ba3c7c0c70f1d1d2642480070b9239a45d481f91bb22c5432c8c5d175a38f446b826d1c6e392c3e1880f1756389c7188995184228bc0058695060a14a47838f130d3e391c0cd8ef1160612ac5d785a91df63c3c62b84a90d721d2c7e28ff51f02134c35f90210ade3de45118949173e3f244e98f751e862ddc7a5868b05b21f6a0cdcba9175a2eac424874b1766001c4238431145a23bc0cd866d06f212d410b8588833721240038ba9145a3fd41048a0d13fa2e9c4cc819a896b2eac5d38487854a0a3c0698bb30a1a10c413e87bd05921f7c1c7830f090e0b3a1bcc661141a281c07f8a02841b0604106419b854a066a104cbad175214a45d584d320423e043a58bb30a1a39a40fc8dd9162a196462e8e3d11ae09b471b8e4b0f86203c7138e31132a3084517800b0d2a0c147838f130d3e211c21885cd145a17242938519030237b45bb82d91dfa150c78784ab04122ea443b8ba68413353c3368a0d13fa2e9c6b38999054a21e423987bd05161f7c104848b096a0de43058c570cf212a433d8f4d0e91212628f8ba8907f2ebc77885a91df63ca42558c2a90731c8448989cc902f31fc62681129013170c4c28bb48fef21c4144866d169d1fbe10f80cb04f91f765a781128fb73c1c2d48bf48fa7197c62b8b830fe11e2e4b1878a8f670c4c5f2477d9eda247c62189a3103e11d2290c7150a41146e5d78a1d0c32102a0a5c217162e14142b48bb30e561c544578aed0296146a3bac9a31ed9148621885208edb14e431a47699c6226523adcbaf11ba124a3a4cfc517661ae47b287488a372c7428d474b838a29223a4c6bf0e69134e5228a0d09a515be7b28f431e950b6671e856f175908ae11582d88e8f239456d473594c22e72394c85d1105044604781108e170b2414146fd904a11d2191c32307de0b2453946ed8d923d2c4788f65129d1b665d9814d08f601dc0e0469d8d3a2eaa36ac66d10ba2af2200c72b168a10021fbc38307ed182e3058d7c87ef104c348413b82761ce41fb46cb9eea0cc2141c0b905051aae0c7843c8d5328bc789469d8cda21740b5469b8e161c240e646918b2a24da261c76109851a164f28ba6838b30540e246738f8e1d542b846718cda2174288464d8cb602b2193c76907fd0bde17b83268c87244c2f7462d9e363c744b887d712ce1d54308c37503e211d2307cf130d3e2ebc215857d184e1fdc5c144c58cc61312304c9951841181650e8619125517fe24d84950ad1177e61a82f48bb72eac3e8885d17a90fee52c83fa85070a240c082828bb303d42d645d79e26169e79484a68b130e0c2c445a38302226a2bdcf131e5212ac35b857a8b2f0b242c741c5838a2e9a2c4c5910ad107160e28b89000d0716003858900462eb450688ef145a1bb40e28a028b1302c4003457b9e1e129c62b8f6318c515be5d58e270b9a30da022c4e7008915b6778811a84ab0954322456389522f62104c2091765157e7b28f788a8f011c22945458132277a29ec5e50bbd046e2bf85a918ad030608b811b02320302285ca090c9a312c307433f955e0cfa26bc6ab0d090116003804489a720d450388f91475129635780c50c21004e009800f09490fe600b801314d5068e10e801307f106864ec81a113b6068c30240dd818a0372160ca670fa20b02182c69b06090a8e151830489a31a6c34e42ff85461a72115c22b05fd0bde11582f689572e5435444a9972a3d42253cb951e9d0b1e1638b9884db09b45cc42fb9cee0bea201ce0b172d05860b08402893b0d2c2b1413982722eb2249c74b175d12262e28bf0890b31945dc4475849a1d6a22cc8db1609112659b8bb0880b1db45d343fd8faa290a1fdc97d17a10fd64cc8bd687c72c945d643dd842e22d21edc42f030a13f4419423990de08e21eac4410c110f4e2d88cb487832954508439b8e6a2ec21b9c5db176506560ca8ba886c7262c394418d96c62ec209bc0ff026d00360c6800c867b11d45d9431f9412224a179cba711fe2282166c76103b10b0e1ae82ac851f0c54147424184822eaa0c1c18302fe072a148c8d50af50a3e0c18b8c84df134c26881d48493135c7f242399442283a119c8ef15ad08b6118805d0471086e72e8b82815b02b456341ed8a7a0bca0eccbb315da22bc26141cf975a1df43e48634838b2eac3368b53191106ee516876681671ab435881cc816328b44db4039943a2bc401c40a386c62292039c4490cb5) (ReplayFast.packedGroup 6 0x12ac19989890b22125431c872b0bfe085c2458f5720422eac5d4851f1fea2eb45d98fc50a1a3d0c241833d094e053c7b186bd0d7e0df440f866d0c5d03de5d780f71f022b5c19440f79cd22eb45d585cd1c7a376446b826d1c4e38d47258e61101e07e458a865918ba38c44ca8c21145e002c34b83050a523c1c789869f1c8e3bc458184ab0a3e2ebc6538fc51df63d5c7fa80f716ee0b620e2ca170e9106a65d68ba90a3e2eac1bc85291cd2173471e8dd911ae09b47138e351c96398440781f9162a196462e8e31132a3084517800b0d2e0c147838f130d3e391c7fa80d5038a001c5d98fc50b9208245d78ef1141216a477d8b031e1e12ac62b84a90d720dfc5d4852917562eb41048baf0a3e0de40e28bb30862001c51688ef01aa122c3b38bfd0e5619b40d4852a86ff0dfc1e48a0911de2b5c5d386110fee291412743c9a04215bc7bc8f4306063d2c5ce894906623dd434587db16ee0b621bfcf81153a1afc810856f0e6908265d68ba90a3e2eac1bc81c5176610c41bf82090cda12d410b858884132ea428f8007145a3fd450689fd174e2664152827d042e08221bfcbad1752147c1bc81c5000e1f34269866d090e2e9a1bccbb5108e261400343338782290450b432f96562b5a194c4550fee0ca2142c01b05090cae63e8b1e865318445d34285803200743f3422f9e5212aa0f0cb350b9a2eaa08ecefd0a863c3c255822f0ac503de5d78ef102361f6c254818d1ec6274c35e86db1f921afc5118949173d03665da84310b220f2206bcbab0cde036206ac0d5175e28244728ef101ae139c7fa8e69175207e471e8bad1bb2235c136800b1756389c2e681451c6a1a5c4bd8987130a392c17f8f57176a40847308ded0b8a2c544078df516ee234c62e8ac705b2308477e85431e2a046c34f84ab01ee12a47b186db0d7a3e0451183a717663f144a488851f92274c0c685290fb5035606b8bad175605144c28bb50b8a39a45d68bab0b9a38f46ec88d704da389c71a8e4b1cc2203c5d481f901ae05146f68df518ba38c44ca8c21145e26145da8b1516ee0b6477e854300161a5c1828f150d3e12ac2d9897b1eae26242738ff5017e08942948f071e1e0ca42948f07176a164428c8f812042389c0c08e6903f23764286843103c215cc6a784710aee3d0c37984a7174e359c1428f630c161adc7bc8679144603541d38f4b1ebe3dd44e9832d065e1a3408e867c865308bc7e1852911de3c1c7c08bb520423d5c2738ff51cd207e46ec84a91ec61af436d86bf1446252444c89d3031a0ca42548f812042139c7fa83471faa3d0c19943299de619d40f08d4f1ace0caa117cc570f9e0352112cf811cd22eb45d585cd1c7a376446b826d1c4e38d47258e61101e2ea40fc8ded1bea31747188995184228bc0a28985176a2c545bb82d91dfa150c0058697060a3c5434f84ab0b6640844bd8f571312139c7fa80bf17663f1429485190b2210c478385731e1e15dc7a181e1094e353c7b186bd174e359c35f860b0cf2035436d8a23129222147e489d3031a047633d811d041b16a477941e18eae2e9a0cdc0f51acd05162738045108e001a06cc5cd1669035e7348ba903f2376458a865918ba2eb471e88d704da38dc72587c3101e066c4c38b77158e30845178985176a25ec7ab8c7f131221247fa800b0d2a0c1416c8efd0a863c5434f84ab0a5223bc06c8ba9033623bc5d68985131221240a28749044a2ed40c0820d0f1e144c0f08ae10e2a035a112cba7175619b45a989f5130a2ed44c3898301a60a945ed87bd0192205a0a2ce69175207e46ec8b150cb2317471e819b16ee2b1c61082d91dfa14a47838f0f0a4e14645d688d704da38dc72587c3101e28bc2a1800b0d2a0c1478a869f0956389c5d585cd1bda26148108bb512f63d5c4c488491fea06047c081451f0239a45d481f91bb22c5432c8c5d1c7a066c5bb8ac718420b6477e85291e0e3c3c477897b130a149c28c8bad11ae09b471b8e4b0f86203c517854300161a541828f150d3e12ac8108f57131221247fa85a918ae12a47b186bd0db6288c1d38655044a22bc5d58b530b523c1c4bd8985176a16448108f5713123fd40c084310a1a3d0c31c857908e21bcc58f83470af63dac5e783c502fa01e403442259f8608944778346844b3f546158fe51fce1fb42658f4306f90516779867501aa12a47b186bd0db6288c1d3814516a608945d58b53176a164481081810862143458b8f430c72085c7a5857908e23d7c379866d050a3dd44e9832d173e3f2c346867d0c5a19ea112cfc312922e7c7e489d3031a19ec78d8f1d12e2259c1bf875502aa0de47ea84950bfe085c1128bab0cf63c7478d896712e21d545a98181051219b43eb862f06ea053c3a242259a9e19b4195857d14a6359419488710dfe328a0a2cf570db6288c8108bb517663f1432a84310a1a252478d8f1d1e86120c5cf837f1e962f3c61140d9975e3bc408d87db095206347b186bd0db60cc41d3814518d603dc5da85910ad2087431c89d31f02149c28c90211eae06045d98fc50af225247a18b9d0cfa127c1128f6b1eda0f1443c83ef01b20f843534145930a4084117832d028a26b45cf40f795da22bc34785f901ee13723a4cbb50b222eac0c08bb30862143458b83810802035c10b82c903a200d433688388e8b07c44ce42858302)) (q (ReplayFast.packedGroup 6 0x10c4ca881f1042060412c85b3014e197c17d8881082206fc5c188d30d4a04740fa826f0c7d066e0bb8baf17661434060819b07da2fb20cdc17717520f845d78bb30a1a161c06a81450182139c1988591090606a42c380d50182139c0a2833102ee2ebc5d9850d09060f842c88ef3175a2ea45d585cd1c7a376446b826d1c4e38d47258e6103f231fc0cd865918ba38c44ca82fb11a6002c34b84d11e0e3c4c34f897b1eae0d4c7c087c71f8a08248108ff513121b1c4fd8f43083e10ac1be881f06ea247c79486b70d7e2ddc3e98400835311b45d3835d030206a20bbc58701aa051406084e7084e144c4d3817706f1109e5d6858701aa0f840a280c109ce17145d580390f8e28744c183310d660de40e289fb15ce208c40e846888033f142548f631ef2288c4a488851f92274c7ba8f5f1e863d2a137c9bb04de182a1f0c145130a2ed20a2c0c1175a05145d543c991a6175a060c58701aa03045c4437f888a0afa060c8ef182a001c060858701aa0dfc5d7850d05b22eca1bfc0c10b0e035460a80070a262b840bb837886fb127c5558aa515620eaa1bcc98705361d1a1a9c983130e21fa197c84115ad074657688dd15c103062c380d50182074460a82d881830cbc0e889f3175214a4060433390aa2b5a198c983130e0a6c21b432997662afc21887de81ef1abc30240c19e0e161c06a80f7182a074410490211f8a2ecc5d481f91bb203046a78b150cb231745d68e3d11ae09b471b8e4b0f86002c34a89891fea25ec4c1898718fe1acc7ab829b15ae10dc5d58e270b9a1f1c2f0885d0cda24ac71881c5022a1f7c6f68b77132a207c410875509762e9c6b38181157e197c17d8881082200145c18305145e1a947898f2909561adc1948bab0cda217435989870c0a10041994329975e3bcc0218efb0db23c3c62b84a91ec63de418186c911e23fb47ee89490662063433d86750c7e35ec4dd832886670544288432f975214a42c380d503a2260c60a8987053625ec7ab8985204203043598c7f1f022ea40fc8dd91a9e2c5432c8c5d175a38f446b826d1c6e392c3e1800b0d2a3fd478382d911de2ecc7e28437174e359c5d58e270b9a1f1c2f0885d0cda24ac71881c5022a1f7c6f68b77132a207c41087550822060455f865f05f622040028b83060a28bc3528f13023a20fc31f80431af626ec36c832982520752060c58701aa30540e880c105b3260c4c3822585363262060c0c106a62ecc07b84310b0e035460a81d101822ebc47782091e862ea45d38483082240847838e2717563f147fa822501ee16445d9843103a203045d788ef13123d0c2418f071de62e9c5d5849f091611ec0a482d917da227c4bd8c1685b3127c07b85910b0e035460a82091c7a376446b826d00162eb42e686971c4e38d47258e6109a21f1c7e289891fea2ea40fc8f8112f6260c4c38f570536066c4d58ad70cb225045528c5d01f238c420f899507560bec04d88d304763c4c1ba891f0d3e2ddc794842b0cbe129c35b8b831ec61afc77d8f0f0ca908967ea8225051e0e0438542259de638f46ec88d704da002c5d685cd0d2e38d47258e6109a207e47c0897b0336196462e8e31132a0bec469860f16ee197a060c58701aa03dc60a81d1174e2ea45d5898912f6260c4c388e505362b6c2ee843715e22b9c16c85190a4e120c06085910a52104c05d8bb3175a1f1c4ef809b011e09fc5d68aab154a1db411242d983a2161c06a8c1511ca261c4c1829b15b62b9c5788bab175a161c06a8c1503a2261c4c1829b086e1f1c35980f9144e28c43c081c4844b2eb42c3849f15522aac5528955083e289c51883ab0f022ac2104c98d13160a6c19741d1982a001c2c380d51711071636a8baa83532e9c62982a501720744080414b943a1f7207bcbad17560de428f8ba881ab2ea40a580d501ee147c2e288ef142e08920a5cbad17562ea428f837881ef39a45d68bab0b9a38f46ec88d704da389c71a8e4b1cc2203c5d481f9162a196462e8e31132a3084517800b0d2e0c142948f071e261a7c723851f0a4e03540c088ef06f206a44bd8f5701ee052c0d489851752147c4c488ef01aa071407b8fd51752147c0d4897b130a23bc06a8f81142e08220a5cbaf1de216a477d8b031e1e12ac62b84a91ec61af436d8a17175e16a47838ef11df63c3c62b8989130a25ec2c885210c721cac4c3814b1eae40844778bab1fea2ecc7e2857906063d0c5ce8f4b12923d7c56d83310a263dd4241877c84133d5c8108e69175a2eac2e68e3d1bb2235c1368e271c6a392c730880f175207e458a865918ba38c44ca8c21145e002c34b83050a523c1c789869f0a3e3fd45d98fc50822109c7a1842b18563bf45bb82d881ef2eb45d4851f17560de40d4897b130a408463f898711de035407b81a9130a2ea428f898911de035410481c51f0108265d68ba90a3e2eac1bc81a9130a25ec4c385291cd2173471e8dd911ae09b47138e351c96398440781f9162a196462e8e31132a3084517800b0d2e0c147838f130d3e391c06a8209035226145d68ba90a3e2eac4c4897b1eae39a42e68e3d1bb2235c1368e271c6a392c730880f03f22c5432c8c5d1c6226546108a2f00161a5c18285291e0e3c4c34f8ff501aa329c2d48fc51e5212ac7a184a71ec61af435f86551e1e3bf45bb82d884133bcc77d8b031e1e) (ReplayFast.packedGroup 6 0x95c5d3858f04ea0e3419040ad912e389c32f8b1506a606a45d58b83015a2fa42dc800503f5122e2458baa8e73186451e469d85a62a9a2f0cbb5174e034c31645d181722e9a08acbab17662ec440c85e112560454336885d0e5609d4289850d175e16541c88bad0d3a294c2e888a916aa239439c47b191f20a322e9cc6d0ba5025e04b8bac80072fa400147ab8b322312264c1d508da0b945d984af1682295c264857a8f3f27a40e5834d05cf0b5417343698b220da2214c11306b106462c88428826b064418b81348eb32ecc218875908f9000e2e685b9175a000c59781d48cff23943ce407780ee2d22061c67f13a22722028c0c3006601423cec7950c091e3e3c782db0f1223e4302478f94ca23dc570478985b6115456f477d8b760df23b4c8f711f22ab205ec2151756389c3b440ab97562d14336863280f301e405580bd177d1dd603a815d03a91db6516897b006d1d9e5d68e3d0b9a2e123a5cb0b16261e02222c42f0a3e1ffc5d3846d088a0d743a4c04702010fe618983f88e8f1cac59086388e8b13fc1af82c68c632eac33388b2838f07c40a681c68c27184c318828c8e6b298c391cb1115ad17c606d80c514c62c4443f458396d2160c63285f08bbf2664429828087f723b41fd4505976a177c2824601883e142a19dc6250676180238fc5db022519e612786788de72ec43598a0d10ba19b437985e08beb2ebc2fa8602890f010c5d74325829a07c40a04323976a22ac51a42c7830a20ca15ec8df0e3d0ace1638dff04da235c6ec8c0d1c01057e5d780430579045e08b815e817f0acc05f41ed864a0c8a056c0ad03d90bc62438830815b0bc4056405180220142353ca090fed19ce3398baa894b036c252431f818a1a9a17dc2fb175d055e4bd831e801f003c0ab402f89fe00ba2c4c589176915ae5da85f3190a15aa167c307059d149e15485268337262c0cd45b7967e16da26bc98109ad068e00781a28b0728fc5da454596121c8a285c583174d0f662a28ba6878b16642364229878a142c5d8415f88a608a41ec82e502be0d7238eca5716f91c4e4e181d48de702745ac456d8ada2eba36fc79d0f3e1b7a03ac1eb004e01d2211caef084505de0bb8bb48bef21cc2fb46ab8b8e1aaa2c2c4390b091abe3578baa8dc72ea415285528dab01544a946bd974e1054029890c89a710bc2e3831d09a517d662085f48d5f199c2e846a791d20a6c545405f80ca017c11e467594c619d2013c1eb004e098a350cb110d8e08ca302c60515b5079660381e485d328a40e542cf85d20b3a33dcbb50706327a33cc7950f6119d6588867191de29da1fbc41f082627ea043cba701a6104c1c18bad05422a6c1fb809904c2021c03681d4875f0bbc46383ae85c70b8c0ea43a39766075416b83a28cd3107c51683b08cab2eac42d864c888b075422984448ca33ddc4e9464d92322eaa05acba7016a072c026810087ff02741ff41e997521bdc0ea815d03d118d60b382ab04790f461b781cd07a21942316c9850641189e5d88985107904465d3811702210be60f881f50dee0b9417c460f91b61c3a212cbaf115e2ebc57684248c0b322c56c45ff975e236c31044d1976a164437d8572850f13444b9828680c721c414486de80b7018c02d83b08bf3072c1db8051918201422eece31107639343e145d7975621a45ef45978cda28343714499945a23bc463894a8387126457a81c28b27103c2bec2ed15a915ee58c8bb28adf23f42298a850edd0ece5d3808f0766018c08542f991fa11aa056cb150d1237d462e8e3305f202b45d54563976a26142b5455995de2b6217dc95f1455047608e82fa833b2e9c08b819c852338fc148445f943a117a2a1cef10fb508065d889870e2507ee6ff8e01175208040fd452781360422290cbb50fc2241a28ec3b1083e252a156cba708a61d64023829d024a0ab2273ca0b1371138e27f851c89a713f428e44d18f0225d414342e388a60b8c257431f91b60c7a1bcc2a50b2d05a61548168846302541184097812e0de2265c66313810e364c2838c897f1d9433944b58cda1562211cbb30e0a17f44568422895b2ed43ea839487f306642e384f483f707ec0ea40938556024a19ccbb50faa28da0abc14702ae0fe2025c1d50672012c1b044959faa104440043eb8cda0faa245c7d1144901be037807703d1121e3c48bae82d305a4131426f974e014c155826e880310045d7444582ba12b20f7c15d03dd10de38e84bf0cd22702213c6270c6a319c5d6440186c2236c4b0860287e7273c7f243e1975e31fc4c3811308ba138a1bec58d08310de65d6859302ce08c21a9c6590fea100a161cba700d60b0a009c59100250226041808906c10ca60ae84b90fc909be5d3841b1801082620783f28353389c718864d1755066e53487aa82ef178c646856a828b19c45d5411d96ee2b1a06acf070d4a1a8478d8f1d12e23c4c4b388d30f76030672e82fa814f23bc5d48529014d00be289850d005e2b82053c1450182161c06a84e705b2029a05fcc5b0395029e1f080c10b8a05dc7798dd911ae09b40058ba903f2066c6a78b150cb2317471b8695175a38f472587c309a22ebc5d9850d1f8a161c06a83e1028a0304273820920423fd478380bf1f0225ec63f83310d663d5c5d38d671756389c2e687c710ba19b44958e31038a1f7c1948ded16ee))))) (q (q (q (ReplayFast.packedGroup 6 0x14244da48b3845e22b425548b18b4e129c456cb6f1e1d200e30c8692898b2ec44c684c488bb117440181cc8cf72ed42ca867a90c7170c21c84f48c53085c10a83951755109e4c289af032105a63148169084d1d265d381190e9120e65d88113098d196649c89350c05189626d8a76890f189424344038cb2100c6f685ac8e3b034c1528276867b114c19e43a389020e8a131c2631751186e7138bab16021c742e68e3f187913ae2868838889b21c433f406b9752014c152806a877f1bdc22683b98dee0ee41df8a828817164417684ea83cf233c43181e6866f0aec19b8baf0c36102a44cc5ad187908f62c88ba902ce0264348823d09e617de02f85f6856b014c15a478b8f161d5244bc8af1412180a449cbab0cda2d4c2eb447988fa306c23c4037930a00da349c8b9176103d607a84031bda1762195cbb1115e2d4c195839a81a31a4c0684539904214e2253cf2b094d12a679584a889573cac25547b39e5212a234fca2f0d3d1e7e5178f148eeb234c34f471d9cbe3082136c26d1c691bfe1368e36801709b4005465b912e196a32fc8970cbd1bce44b8e328cb32c5432c4689962a1a2207ac0f50cb1045e08c81168bef1dd45d44515802a1bfa0b2c99b02c912d63798baa891b0edc3cf447f896a2eaa040c515176101fe040807f091a11fa2efc98518110bee17d8bae87fb171c1fe425784ae2eba0a5c14f02950b9e18382e6861b085c2ef4051861a0142252c0c9094914c638e8bb482ff05fc298454795ba2ed200fc01f17510f665798a150bed0c7e06d831e801f064c00742b39202107c1ec42a391b6224a09ec5c10f6504766f682b3027a38dc44c8e3d085a22b408e830481a31a542a382a2806700cc0cb831501a122b607a8d669137295c2ce42c788860b1a216cbad1c7a17342164899801638dc34a41c78a1a071a102c309063a05645d742039886080c1028c70819b2e9c209805b011e033446146ff8df61bfa43fc871015521ce58883468a63058c298464d975619b432645618ac22eca180c5910889078618081e090db2eac434866d0e621e4c2f745438a862eba42ccf071e1e05b21a1ca130d660f0a042cbaf05ae02141a1429182062e82046c08d08f907860f08290850f2c3c14345af9376153c2d7854a90ab0c941ae48538d16294215bcba700a60ada0f2cba90a52059c3f382ab00a6079228acb530a290da61c1836889cb13945da47e18f8e21643f04107820e252a424cbb5049e0e520b6c90918ad04ee0b6813a8a4b2ed41c185c10c71016e5d3808f00b6277a015c02b122d10864cc86b304ed0026210852500111f9e5d480530a521f9a2fccbb112fe1dc201ac1cb006a17e217dca1d05f5082612f8208803f0614010801f0036147c0f448418d6624aa372cbb5095a32345b9453f975e189429f41658f4a05940e546e18dc21b9241fcd7d1af626ec39d8afe907b29bc5368ad317fd20ee5d38413021d20c67b589dd1ed9208e14781ca84c7079413143778b0e0dda40ec8ef127d206651e8bae8463166c5b6823090272ec45e28606879706041e545478bba203a25bc5c710120c82119c6b314f5031606d80c504650d465d384b709720d74209810106a2151a14cc2991929204620f8bea86770aec19d458f8a5a0df2138cbad0122017411b425f84d609d412f8017174e034c3168bb0802f005c0088bb508960d3a12fc27104be2e9c5d4858f13c91a8e47e84ae8d3f1a7c3518b6f1e2520063b1847c8b5b2c542d641a9857611da070c0e101ea359a070c0e116ee06a23fac0e902011fb63fa8bae8a732ebc40f85390fd91fde3598a2d12011fd61b687ed983220423f3cba902ce24522e9cbb102260e6a1dac2fb12be187c2e940bd9cd202f4610408b92f626a2041c08301160ed23b3cdf518b9132e0898ac083532eac71381a9042a1d9a21aca0d0d5a132a0a3c435028d07ae43e8780804f009c40981ea889f2b64302844e8b4708542d140ad815a3bea1fec18f01a60ff45d540138a52004a3f2ca0d0f4110b67258e6087633c1c2d48c8680cb26644bd842c80bb017403283b08dc71b8c0f447e190ea215a3eeca0d0fb719b437447d38576029a3e7c14f02891f0e4c289d68f772eb42ca88b68f6b23941a3419183222ed238fcbb117561c7c37946e787060e1c34c8bb08be7166c2ca85f28bf717ec0698ba68cff053c37c45fb903223bc07c8bb0837f00ec0fa81be8b07160c5da45e186e624842fd85130df107ee42e81fa89c313845d445db90c6176a083c10712a9176e3ca88828ba3217431845b99752163e0298ba902c61386294826289171c542708b7e84670a6c11943c393f6320c4fc43c191ca2bb430243918f320f02119cb110465045608a8ba7019e032c38b42f597562ec44c28b450de5095e50e83c283f7199c37341bd974e011c5a6415995ea19fa0a3c14702b1045608a8bb08297010c3da81bc822b09c4135825f1032095c2f08ba70b1e07ec5d78c73103209d42e885e104d609c412f8257174e163c0fd8baf154628344c48b1705ea2eac395839110ba19b41f585ef02962e4c0a785db022a06f20fdcbab04d609c42f0825f04ae2e9c2c7827503f62eb42e88a0d10322174336892b0f8e010c31682b90c82260c4c3872b0bde053c3c9850d03790e36245811286a713ec26f84f483f709ac13885e104be) (q (ReplayFast.packedGroup 6 0x2ebc13582170f8e1cbc5d342f1943a19b40e4872b0bde294c0a788a916aa05ec17843478b122ccc0c885050e2a2ecc3958347153215ea135c341070616445d8866d10ba015422081d100ce108c133821f04a609ac50681030942134437d80bf0e5602e415d86af17661c1452780430bc1108e2c8834107062ec422081d10b12125c21188f1174d11065d68167042a0f8c5d3442397122ec21a0cbb1067f2e9c19f82170f8e1cba19fc33f11de0d02033c06703450a1e57082870c0510365d382a5022a04021f8c11308b90fbe5da8a63035e17c419143e9890e1c821f2c0730c350f3e5d3841306fd0f3615d8721038631221d9cbad16ea18da1bfcba705561f8a1a2cbb3149e108a1a1cba701a624621a0c72901fa1acc41b87d10f321ca218ec31d0b82161219fc01f042e1f1c3978ba684c7128c24d826286631acc0f3432991ca0d0a171c32905c50c56337821a86271aa425342d19df60652166cb110c490afe78d8f1d12d625c44b3896f122e294a156cc3f00e50a6e5d38453024e0ab211ccba70826026439641d1930a30220e4c591086218e2079c0f30cd106563cf88b0830b389c61e415f96162ba456d40df883e104c4c740db92da0a8a05cc5910702139200fc01f11ca007c5d88a0d0cda1acc02a80b901be26bc06d8a5d13f2107c1f48527150e212206fc181003e2ec450686b30552217402a8ba707ee0b343598bb1141a19b400f80b9174e0fdc154885d00aa037c0e8805510ba1acc5d88a0d174e0fdc081866d003e02e415f863d110e0aa406f8195053607240af818513de06040ab8943047226ac3bc85df039a3114168843f0882179420981fd13d2026c026878285a3026c48c881107e2165c65785910c7107465d988af15da082c5fd89bd030a26fc4a18afd03a20f3c38a859105f10b365da86e516e612b4387859b138a1c540c282f9088d0a6e50686b3174e0fdc0c08a0312f6044c2fd890d04722c444d54239888e164421882f8835f2c444d541959762007c06f80390d662834081866d01720afc31e8887174e0fdc42e805518e603744fd8983053607240af88750392250c5138cad15b5037e5d886b30cda007c05c80df0472037c0d785c1176228343598ba707ee01541548405030210e427e82cd032a1bba166c4df09e908e65d988af15da17d4105892f17f5082e5d98b53130e044c26e84c2835f2ec400f80390d662834081866d01720afc31e8887174e0fdc42e805518e627ec41b81c902be21d4315840d144e29e4573853b0bea2694357416f800a19ca05cc85d0c3202e20afcbad0c92195c0b7859681bf2ec450686b3174e0fdc0c0801f0552015427f80df051e10142e0831308a220ca06fca0d0d662e9c1fb866d0552217402a8c7301ba02e440480f3106e082c06f8bb316a6137416640df974e10e408a8109012a0d7c1a9401f91de007c4d7885d176219b45d78043141a1acc5c78a5d079a0f945da8b870ee20cfa06dc9af1405007e477885d176219b402a82a9003e037c11980f30d66283408182bf0c760b440af87a90c7a221c198859702de06bc5d886b3175e13fc11c885d176219b402a82a9003e037c11980f30d66283408182bf0c760b440af87b701b508e65da84ad12b21c5428f83f8835f08e456d81af12862c2c32485fb0e86040206dc5c30cda217432a85ef0e560eea00fc1811762283435982a910ba01545d388ef07ee0d045d3801f175e1acc5d88a0d02060aa402a83f7068a036c18a830f080a0fbc0e58101041604140798331057e044c31d8a0305a2250c0af87a915b5036e0c08bb10cda217406d4345868a171437a8ba6868b2ec40c0885d0cda036a1a0cbb50dca0e545b98b87130a1c542cd8bb31406111c23681850ded0cc607987bf06fd041650686b310ba1f744204103820a040c3ed401f91de007a0c2cba70552023c5f585bf1386165a00fcbb1141a2e9c35983f7175e13fc0c2885d0cda010c1548055088e007c06d831306822e241d940db941a2e9c35983f712b203e44fc83c301ba2ed44c18ba7175e0aa402a84470b220ecc0fa81f10dee250c27982e50106025447e8049068a1ba416c833105362ecc06d87de808700f402182328dd306541af41fb8e7607ea334c10306fd037e06f87f4881b249449789fa87772ed42c884430c710486334890082172e9c0478121081a042a1bfc37f02bd02e650986b3055201541dd86e9174e047c05c810092431cac319491981361e0a48bc87d10ea2d42056cd671de62ebc2d388b1107e02b248acbab0f8e20942b844af8b221bec257444d97562d4c125824d089a18ba489c41f08261f0a1e7cba911ba285c0c3844683cf264415140db8a1a144c1e78bae8193032406d81e69113261459c47dd823e1f72253c5a71112129a484cfc51766214c34589d31ef63f2464d409381262eb2483c4fd06492416588849891ef107c516893309e5184e30981da91eb10c423648f1982e0a3c37d48ed8f322b621c6c38d0969237e2168e290bb9235612f810c8fb721743ed45d18ba22eaa469cba7054a2b2a467cb53176123362e2871c919311b40ea4057974e104c02b42718dde0f6a043cbad042a2e9c04382a1082609c2151ca13054523164c489850ad1214e4298bb0917314a403547038e062ed245acfe5158a3f9a0c6cf57031915f62c8857c8a13) (ReplayFast.packedGroup 6 0xa240798c4f029605ba043cd4f1de63c1c46b8d6701ea1bfc2168bad0b9a38f42ec8c3f1c8e03045918fc517662e9c3e38f571c4e0afc0568c3d1ec6086c35d8efb0d7e3c3c62b8f4b0db63d7c4848a2317ea252431f88850a9e30ec7e4403391de2c4401787c7149e1c0416c82f1065e1c9c199822501ce27dc3328a3100861e042264021803a2ed404385c5070600845d687c7176207445d981c90e561fcc0198baf11ba2bd424980f190b603ac07884be80672eb4043801d176a00845d881d117660e0c2e281c90e5610c442d87c701720774019866d071900ce0198ba683a3216c3e3847e810f00845d6879511de057c00e8bb1010e2ecc066cbb5086223bc3ca85910f8e206c35987290cda15cc07c887d0e56289c1ec87810499021e3ca88ef02be216c3e3876b19320bc42ce8acd162629644a080f9144e1e042b84021803a2ed42c88bad0f8e00841c1885d030217140668baf11ba07440668087175907465d988f5022a07245998bb10e56094c336814502d61abc0a7849303862e9c37b841300b5021e42e87c717622d4c04340cd804200745da85c5070616445d680cd176610c40e48b3301722ec439582530f9e23ca066cbad00422e9c42e8bb10cda2d4c28887c7049600745da85c507061644033818101f60a3c25a886105b200142c380cd0dc5021e5d785d5105e28245e54021810e00845d98bad11de1f1c35987e110ba32645858b1317620bc433680f9144e29e20a0c451125a03e209cc047088d045e78386a908b903f65d78aed0f361e6447781130852132c2288a59124e1c22043c79b0f322ec40898320804300745da84310b2223d44778bad0f8e2ec45d3885d03021acc40d866d141a0a941fb81150ae6016c012872b03aa18cc412817c803b23bc010801d17620fbc40d87d514c62d142f9862d03a2021a05dc3af0a3900f65d380bb00ad00765d8803d130a2e9c31687950042216c11c804708260264155889b176616640b3801d075a045c5d3862d004208e4026889b176600741c080fd0282071a07ec62d0042059c51a80fd0271045e5d7862315ea14d446e81d308be14ac0a088a1022e16820e3c7a50e5d00f65d88021007a2ecc4c28bb10c5a21743ea8b4514ae222429881670272201c05540e791de281201ec021174e02641558bb10faa26141d683c5007a227417a885d0c5a02ac05d824500ad00f65d88985075a23bc5d38b45003a1f540e380e701be00f42b141d787aa0d320e9c31f0cf1071e3168bb0830706045d388d300a6106c152885503060b0a0b6c4310b4900865d6802103a22ec2010cbad003a00840b68141176105b65d6802101fa2ec20a0cb450faa232c3838a6d14de1e5442e814501561fec260824f09b61e4c1464025974e011c012810081fb19b453887d5168a22243fe85da804300845d6801d01cf2e9c52b8bb3119629bc38a885d0faa2ec45a2866d0c5a244c01e80e714ae2ecc0c08bb115121f544d982f481cf2ebc18f86931156130419c8805015500f608a8bb1168a21743ea8383130a164402d80ab104a05f413f84b480432ec401087d505e900863168bad168a05b43ea876f0cda007406380210faa21740638ba7082619b45a2803301f600f407e8bb280432ebc46e8a1d063e039c5d382a505120604209819d0faa2d143b78a8906a20504191879911da0084289827f121621ec04a871681cf2ecc0ec88af10321d842628802807b00f40ce8ba71512143437c80e713be060404a86430e2e0be20b6c383070e1b0a0a0c28908260e0c2c884310b8a0be43c387c10e15044677e8f0f02d903f652b84ac81f70a240c0803309120c3c1bc40f3851200f40e3403f841a2eda00fc3811045007600e89851761007600e801f174e104c531805501a60dfc5d685210b8a040a00fc33f176100763ea801d10b61e5400f888280430c94289848b0a561ffa00ecba700aa1f540e9841301a60dfc5d68181003a00fc5d8401d97661b9c5a18a5716fa1f1402d801d0dee0a94223401d96861f14209801d00420b942b7846b073623c45d7403f81e60eb43ea8b450f8a11b4544801f174e21740e980d30826015408880fd0dee05042868513175e237407d8a8900aa03f41d687d5168a1f142368ba70826034c08886f70282143401f40fb90ae232c56c40f38faa007c42e81d311061f5400f885d01f601543cc80f3168a19b45d384130686191c34940f38cda2174079823283a71acc47789591761006e07280eb1101006600c801b0a11060e2c38c1c81fb2e9c05d87d5168a0eb43e2846d01fa060c3c3835103ae074c3d640fd974e104c05d8095080a015c0eb87fe807f2ebc5d380550176104c08887d5168a1f141d6846d0dee111c157829d01fa23bc1148baf1412015408886f70c1e0a244978721189e00fc415832484531f545a287c5075a1b14550884906c6228c1e9838305de24f423584b304510f8e21888f507c511762d3820d05a1114644b8bae88833bc42b6857f0951108e1d98527047506360c689d287c72e9c3ff835d08190d1e21582d10d721afc37643419446408426c42f190be2bac273426b96f6123207dc0fd01f6215a133c7d70fd9028e4bd80a282071acc1a08bb110ba16441c1842311ba287408183e30f8e0744135834704ce094c1788bb30c621c421f1cbad042a059c1f18ba68847))) (q (q (ReplayFast.packedGroup 6 0xa9442d88ef0f8e045428084f909ee1e5c2ff80ef0fe619cc395875d0c821494129821d043e16340f682f311fe2f8438d809b075202d4026864705d2000419b81cc811b2ec45da8013001e170c5d38283043e2ecc27e821d0d660a240cc890711de2eb408a8a0d14ba0fdc627808d015e187c5d7835f06a502be5d9800f0332241c1448115189e19b442e85c3174e0a0c10f84fd043a0a941428bad0f8e041405a82d305ba1f7c2c888fc802702bc5d88bad0f8e003c5da85c30026206c39583ba815f2ec45d9885d0cda08cc243800f0d662ed42e188ef09fa2eb40cc8a5d0b2202ba062c115174e039c15283f701722c9c0ea408d8cda21743e380050ce6294c3aa814f0e5602340e240b9974e023c091810e815f15cc2b4872b04a62bdc0a240919de22ebc78385a90791021e0ea82e50d45020e5d78a090bfd014677d83b080832ebc5d98201176222bc5a98a0915da1374105813a80670fcc45a8468804b38f464940219c4e0f9200ec68d1821004e42e8a0d0cda03241c6400f802600745da8021001e1644176852904be00cc3ca8ba711a6014c20d88ef02320f8c5d98aef0ab2285c227871514b2296c0ae85a5128223f41c1894511cd004e00e8bb50042003c00986b300660074010800f00a22ecc5da859105da097c0208ba70552014c20d8c59121a0092009c013175a179c14f82150896209c04b81ca80a32ed42c8829311ea05745d8825f10b61acc2cb88d301ce1c4a007c033023a00745da8083004200cc0078bad04dd003e5d98159175e086412f87950f8e038c5d388d300a6106c1528beb013602540288bb113d21234323800f14820d7405c879d000a0b5c2898ae916222b5c53286c70e3203e443e8a2717561f1c3ca8bab0f02216c55e85710cca19ac3b2861313d5020e010825f006600740418bad056d020e35980e301061e545d3825f0d66010420d80530a4e21f446980e30f8e216c5da83830b8a081437a8bb10dd6165c33686470192290422a80b90c961d0a041c8ef010e2ec203bcf5700ed0176048805d046900ce010803304be0ada03bc6db00963d8a037cf570d763d8c7a182d080971ecc45684a88067008400e8bb5174e014c20d825f11aa0a943c1890d012a012c0198bb08097012c5d382a50a521df42c8841b00a624340c0816d11ea01f42298077051602ba025cbb3004b00745da859100420bb429480130302106c025801d176a008417685290026106c029802505da106c0068615076e0cd41b0402597622bb45048025115e0312025cbaf001a18541db84af069a020c037804a818b0c6420040af80561c8203ec529174e106c14d816c80672eb40578bb300422e9c02987c7003a2ed403e8033149e2d4c07d80c50e3d02be42e8ba70042106c029825f0f060254152818111aa00745da86b3020a121c066858f024200745da802104be2e9c066841b00a61e0c04d8bad0f8e2a1c46a81050d66239430f861914ba115407e811f030602bc14180e90ea20822057c00505c220dc3aa80af0582173c0ed40fd91ca2eb43e38a87020a186422a85450c3e00e4359885d0b2e07ec3a18b0f16e226ac11d80fc82432ebc006850d091a27a40c4821d0292165c14c8641038204b40fb876281fb0fc40ed40cd974e008420d88d5020a121c359805304be1e0c04a809b054a24340c0801d176a16ec2e285b304b21c841dc86f7000a0b840578baf001a09aa057cbad11ca187c30c8a5d0eaa20dc322859b039d02966be87411af501f65d98a4f16a62ebc2bd88af15da2eb41c887c705e2239450483c10f6a14bc143873d0f36061c54b8a950e22044c34d867702d1010e5da85b10af20722012cbaf15da22bc07e8a090cb23262010c01d176a05bc2e288ef0042059c10a8595174e026445b8635104a00943ca815f00862ecc5d880cc8087216c3e3876b119e14ca012c021003a2ed410a8595174e026431a816f0b8a09cc13a85b30b760a7c40d86b3004a02bc03e8bb510ba059c10a8595116e1f1c04c863504b206bc5d98bb10a1a245433680430cfd01f65d789010566048420f807d014a1e1411e41af976a165410a80990c6a059c45b8825049619b45d840af815e090c123825482df00840b3801d176a08542ca8ba7116e026431a88250f8e217440d8b171766092c3368bb082970fcc45a8bc0823b293c2ce4103974e0264209853c81eb1de41ac40b98f2a2bcc30240ad86da2cc40ed402f8576070c29f4021815a2ebc46e8021035e00745da802f0b8a040c18f8afd176604545d88bad07061f1c3598113174e037c3bc81cd03fa0ac404d8919009a164403388c2815b007401780ad17662e9c14780b881cf2e9c0238129081902e65da85c5070610c405c40ad91de2eb401081811622285c3cd8a4f15c22ec45a9866d0f8e02b40a7871f0512247206bcd7d1af6153c3a0880c81ab20fc06b40ad949e2d4c1978510805f008401787950d422eb4477815f0f3a2bcc5d880f910b61f1c42b8a2703d6245c3dc8532810f19b450680c9106d00be01088ef035e2ec40178baf0d660cfc18f8836805f376446b8bb11ace03d437f842d174e3d0c0fc802111de06bc7c08b11175a1f1c71e801d20423fd4017803317662174359866d067e283441b8ded07ee1e6c3d884a5057a17643028729023a3bcc61f8e4701aa10ac04381150302) (ReplayFast.packedGroup 6 0x166414081d508a603cc3c38baf0f4a180401b402784122ed4596802714c60e545d84027805203a414f8289030222f410982110062031c013823880632ebc00f8ba6804f08245da8bb1168a00a42cc816701d20a7c1448181117a1aac0138bb1005203a40c0843d04122ed45968a4d1949009e38a8a6d078a009c37b803103ea193a018c2850e42114c01887870f4907d63d387a3156a0b6a01ecba7054a1af2014c209176a2eb401485df176100a61048bb5175a1f340fe8bb103ea2ecc0148baf11ba0e544c28a090e2a2fcc22d8209175a2ed45a287cd0f8a11b40c08289050a08e401e827f0dee029c0a683cc805306040fe81f5176608245d68bb1176a09143e689b3029e00a40fa8bb304122eb45d88bb5168a07f43e688dd072a261438a8bf30f8a089411c845a805323bc4c282230a1a2fb4014422392b21b4432641f584122eb45248bb0827307d409c41fd84122ed45d687cd11de2ec45a28243072a26145b98bb3174e1c545f9859b054a1d240ce846d03aa088c07981fc833b067406f4139854a04e2122c209176a2eb41228a63047a2ec2122c209175a2ec41228a49176509161048bad176223ec5da87cd048e2ebc12583ed0489092e1ca898508b5091e1048bad17622ed45a288fb0f9a03cc1ca8985174e1c545f987c5054a11b43a481d5033a037a122c0e910ee2e9a121cbb5130a1a6211ecb450f9a2dac4444231976a2db41184239974e104c0ce40278b0e009a118c231176908d6358808a84670a942dc42319322151a114cbb51322298c2c1403d974e08245da8b450ffe00f42098bad033a1f343e284c8844f25ec061422581e609fa0e0ca23168e1ae44ea86bf1f921b4c7ec8fef0381070e0b18fc9024605a40e141c99fea072210dc15d097212c200cc019101a072a061cb7501850076090867d003907b6296821a839f2ecc2088fc51faa073c7ab85c90d72157c0f6421b854e1062009cf07164616a41178bb308223f147ea801284333f1435c86cb060607aa009c013035d083e7fa8574841b23bc39141218b020482105ca4b024107465d788dd0e9d048609081d0841303a43ab8ba6840b282c4358a0e83fb1fcc04141af8d523bec0378f0f0d7e315c3648077035d030e4638a2d018507ee40f8c0a83df107411341899f8a062204fcfc5013e2eca0f6c6bf144607ae7e28bb31faa10440e241d9976614341d141598dee07bc0ea409f82b2202c2ba811f013e08aa0e9c1f90ecd070609181c083a3047c17b41cf828e3d7c35f81490d92288c2f640db8d66036a0c4cfc90311072e35b877f0d7e0d020e4c1231fda07060e082f6835f048c51181af05ed07160b185ec83873fb411581c18aea047a0d7c993023d06267e28bb302b2202c2ba811f05ee027e04f81878822058a0c1cfc902b105be78386a5041a1dd20b6c32d0d9905a61968fde82c72524366415992923f7a0a4cf651ef5051e7b186ba828b3d8c7bd400b80161a5a09ec00b0d2904ee80f8680826b407c3414123a0421a02090d0210d0d047e8108682817724ec05d405d80ba2eb2033c0671769039e47580e68207004408140f3830203ca08ec3b5175d04660e48bb4822b22e45d4410f87121452082c479176503ee07d865a81fb0c4c08b40fb88061bca05ac42f0a3e02d201ecba701320f1401e40f58a520b8a078cbad16ea108a074cbb11712003a028cbaf1de20142073ca2d117e255a004c58b055e0022066c7610c5d032621987170f4a08c2062c21d02fd02de7e28bb320423d347b28f79144625244428fc913a63d0c42940139faa2ecc2088fc520423bec1d88bb10b923d0c1a3400f801e004c2218bb50faa1c541ca8bb0811b253463c89508027003c28f801309fe0fe4046862d176102be5d889850735021e2aa808680272e9c04688ef175e1f5400988cf142602dc0578a4d0a6102be0b380af042a1eea05bcbad0026233c04687d511de2ebc50980af975e2bb405b408d801e147c0578199176a164404684ff09ea0c4418b84e5103502365da80af11de0314107808c818b2ebc477801315da233c5d687c7175e284c05bc5d104cd02be00784b71761013602681348027004c5d84057812a0ad2009c0130faa003c05786e5095a2dcc2cd8057130a283441e40579766003c28f87ff08da045447780b5175e02dc5d38057054a023c22240b79412003c1f5884110ba1acc2438597141a1acc0cc84fd018902d627d83f8815f02d4057800f0b860a0c5d340b5801e004c4778253043a097410f80b503da0d7c5d7888f0d6502d600785c307b62eca057c0130faa0bd2009c013176a003c2e1820f11de0232041cbaf15ea020a046c6b314b9004e5d88ba7054a004c0078bb50b862ecc08a81990192023405b851f0b2220cc18882c909ca19041a7814702c6068c23084b105ca0e841ce8cb2811b2ecc5d68013011a02bc00780f1174e0a945da8115175e164457a80b50106088422240b5975e03c43e38af501c603d404180b50fe503265d98bad00260234057800f01e204545d382a510b62ed447787c709f614043cb8baf0106088407787f30ce61d7405a80f5060102d64d283e0815f003c5da85c3033202bc419800f176a2e9c09e8baf14120e0c07882a511de1f1c0f6825314661cac3f98af50c4102be0078bb5174e04f45d78a090b860e0c287841301e2)) (q (ReplayFast.packedGroup 6 0xdc6288a27146211cc3c0887e8043002c0108baf17562ea4198800e80432ea42e28ba703021c72005cbaf1756002c01087f7001e2ea2010c5c5005a008421c858880432eac0108baf06562eca03ecba90d1237b40e98e271c6100b6005881b005a164458b402d80162ebc46e802117662bb42c48715038623b406d402180162eac0078ba880172ebc0ab800b175210e42e18bb1032216244c481b88017047400580b11761002e03e8baf11ba04745d3800b176203747a181410b6616ec7ab8f811fea2eac0ab809f1f8a39a42d48f071de21a245d48ded03f2074c37f813d05fe1a94215802d1622094c6ec85ad187e16ac4078091175207e404c85951cd2104431a8021175204e40c087e9179a2f3c371823f0a3231c2010c77f144606bc7af8f4b00420142016cf4300fa3c1c5d785a91cd23bc46a78689175237b40e986ff027a0bfc352842b03f204745d38bb11eae359c7c08ff51756055c04f8fc50272389c71885dd101e02440a381cf0d7e3d2c0f5805114460f94016877e80172eac03e8157023a2ebc7a18f070b5239a47788bad0b9a1a2471e800b05fe1a942158ff5175237b40e986ff11be203c0488f4317623d5c5d38f81013e3f14734841103162ea409c8181175e23743f48bcd101a1b8c17d81d10fa5062e3bf8a23035e3d7c7a580510c12389c718414182ae2e9c5d5809f175206b40c082a5084104762e281570b222cca04fc11d031e2ebc2e188dd174e09e404f818b175904765d788dd034a284c08e8ba715da2ec410088af084a00e412d81cd0a361a3c56c85d317522c4c0a0876102a61cbc3c586cf0ae1069621885c50b1104e60c08138831721c45d8839b0cda1a9c4c1811317de09020abcbaf1756236c020410d93ca0a9413e4041975e284c5d98bb10082186421240f791ba21ca03ec07d175206043f38ba6813f165458b838b071229744cd83f480fb2ebc5d88bab00fa027c07b8bad021a135c503410d801e2ea204fcbad175601f45d78bb1013e2ea441a8029030223345d3409f976201f44c28bab168a2eb45d78a1d0cda213c2c888e5021a10c404f8bab00fa2ec45a28bad130a213c3368baf143a236408684310b22049204fcaa314ba171442583690af221441de809f175104965d389f11752060429482a508da014c133410d975e26142248bb2813f0bb40c0829703da0b1203ecbab175e062c5d9807d013e2ea4007831d0651027e5d7809f00fa170c4728a5d0321027e03e85c313e22e9c3bb8ba880fb2ebc5d88bab00fa1acc5d48157001d01f65d58e69175e2ec403e87331bb223940d285c5143a0f0c4fc898901f2107c7c08ff503163f1434484030dfe237c4078bab175207e46f685ad187e18247788e3d175a173400582ff0eea3bec3cf88b303023d5c5d984110afa14a47138f43187a0b4459a856d00ee3d2c5118f5f035e2f343718ba680fb2ec40d285c5016238f46a7868917562eb42e6800b1de239a417f8ba91bda074c37f88df101e1dd45d88baf11ca06942e280dd0d6227c42dd85b303162ecc5d3841b15a2023c086807d08aa049415280531eae359c7c08ff51f8a06040fc847304d6389c6ec8e310b5a182461e8efb166a1e7c459856d088201bc03b86bf1446027c7e4818d03be153c052880d035e3d7c7a18f4a834b06940c581ad97662ebc4728a5d0b222c5a0d2cba713e209f41528ba8800b153c2a5800502b1062e5d6818b0b862ec40d681a5175a062c5d7842718e506b65d6818b13e21acc5d385c30eee2ea20d2cba9175e2ec44578aed03c623945d58bad03160c74020418b97562ec41238baf15da239422888af03c600e45a9866d03162ebc5d8824711ca29742e28baf11ca2eac5d888af15da078c2828589186601020c5c0f901ba20dc0c581cd0ec21f2457081a5035a1e043174247975e22bc50e88e515da1ab40e6865915c106e61238ba680532394014414b90de052a0d4c1b7037206a450c426b83660ddc53b4267921a1b8a0e1c79b11d22b620d7c6b913aa1afc0e1401b90ca2ec200cc1af00363d0c5d88f57035e0b4400c41cd975e287452c8a5b039a2c7439c4255921a0e8412a425f88760d4a12ecba70826095c640890c84b32e9c04788e113bd0896112849484af2e9c209805b15aa0bac2f2424b84962cd212ac29b08d5094e57a878e849b2ebc311874c83ff12cc28181fe84932cf41ec41c19ebe07020fecbaf11c6095a092cfe51fce133c12484d5024a07f2125c54f0cbd032e50d847280af2e9c15280cb00ad091e3bb88e50d690916537824f0d622f9a121c26d027900b60168239814a203211ac98508b504a60948100844b06347e442098d620822084c35b06ae0422093cbb30eb211f409384528447261456980dd112a093a104c6ad06dd07f60938bbe816325ec05841f58ebe076a088c1111e9507864778a2d148a08d412741459ace2e9c6a7877f028a3d7c7a5811101ae0782079cf0701e506764f88bf70f8631e44ac40f38222315c41f81e081d32ebc46e87ae818f3f2c0b4403f9e0e00fc17e4031932202c2014cb2b08b5009e5d88209176a26141048bb5004e2ecc52b8289030200a43814027851206041048bb5004e298c5d8839500532fcc445402791de08245da8bb1130a2fcc5d3819d0052009c1048bb501d20a240c0888b072a1c541e2829f0e92) (ReplayFast.packedGroup 6 0x63c11086e280b3020c07589771bb2038477d805100ee3d2c5118f5f168e3fb409084951f9227540c680591019020e7ea800b042e2eac004802f042a2eb401c8bb308222ebc2d48f071cd23bc46a786891c4e090c17f86a504da10b44078b23045e3d5c609805b1e8602440a38fc50d7e1b242e68e3d123e16bc041877f1bb20384511865f00a22d1c59a8fed0a8608940904039975e00e43368a1311ba2d4c576881904b614e431986c10c5e1864367895d10ce1d8408988a513c62f22040cba91bda0472032c4731751016e005802f175608545d6805b14c608f45d8405b805e2ec44c28bab175e237400585650ace155c10a8bad042e11645d380df174e2d145d78a1d175211cc09c825910e202ac2ea882501d205f446440598496150a017cbaf001601640178bb500ca2eac10b88dd0b6e09a45d8866d168a25fc2f18b6516b632ac5d78009176a016c0518ba880b300bc5d58baf00b22eb202dca13080d00be0178bb10016085c5d58baf007a084c1088081175100be5d88bb517562eb40178a63047900be5d68bb100ca02dc5d7800b042e2eac01e8ba9176a2d14132825104d226141ca83df14920f9c1cc87c5174e1c545368bb30272016c059846d03d20be40ea8733000e1c840a6802e816f2ebc5d58bb100ca002c10b85c7007901965d48bb1176a01944bf8baf00122eac5a2866d0016085c423803d0b6e23742f18bad16ca2d6c6558ba701a6028e4e289c70daa0f3a044cbaf11ba0932032cba9175e002c032821304222eac5d88217007a02065d38103082602643d5406597522eb40c08baf11ba2ed45d585b70016085c5d88b450cda28744c283950732178c22c8ba714da02cc5b382a5140609ec3de816b0c6617545138063013a1fac3ad8781121e211202ccbb5132219840d686b1054500265d8800917122eac004800f175101065a28b6d111100f60e78bb4801300240f28ba680132ebc005821717562ec40e18bad039a00f4040802917522e9c02982a5008223940518fc51ace17247c08e691a9e1a246f681d30dfe237c40780bd1de23bec3cf813d05fe1dd44598e271826173471e8ff5030207e42948431022a04e400484e1088e07dc0f9805916ea027c13184911bb216b461e8b350ada110435c86bf1e8602dc7a582fd0abe35f46bd89bb0b5e288c0968159047606243b1809b13aa15cc5fe806502123d7c4d8808880b32ea401e8bb101022e9c02982a50302111c0f981f7039a002c6098009027201045d7821717562eb4014821d043e10c45d38053054a106c2c880f5121a042c0678763069a1342014cb4500520162040ce6917521a246f681d30dfe237c407800b039a02f47788efb0f3e04f417f8775116601bc7ab8baf008200f44728f811c4e304c5d58bad0b9a38f40e18ff5030207e45d882170a5210c42c882ed043602042c884310bbe2a8c46c812481033d0c16880811f8a1afc5d382a500a604e42238bcf0efe288c0c489d51ebe3d2c08d8b35187a16b46ec8733036606e204fcbab175e188c3998af501c607f405940818cda2ebc50e8b53115e2bb41cd808108a21cf40f1811302f61d5406640438d7207b201ec1cd175e0104472800b0ea22eb45d4818117622eac10b85290862010c0518ba7054a034c20a8053027211cc35e803d088e114c04481ab036211ea021cbaf00162eac5d88bad008207340f38ba90a52304c0c0840f0706164404f80430afa212c1dc8ba7054a014c22340a38cda2ebc50e8b530e1a1cf405141ed88223d342af83030d92048c17b811f0aea3fb45a386cb1e861a2a0f3cba90aae159c2ef81e70cc2281c5d386a70c21079e5d485290302164c47a86e3174d07365d88bab0016085c5d78bb5039e2eac5d88bad0082073400541cf872a239411a41cd976a2d145d48217072a0dc44c287150f8a11b45d380d3007b2ea42948181174e00f4371404197562ebc472804083872ea4291818117622eac00582170386087c10e831b039a2eac5d788e50081073627e88628387070c26981a483872ed45d989850de106e64f886b308e504760fc889880172ebc005811d175606e40078ba883730cc45da41af8132166431a411d97562ebc5d4800b023a2e9c3978bb503ce198435881ad976a093c11841918cda29ea08ec1ad031e04740c88ba7175e236c0058ba90ee606ba0cdcbb503362ab20d7cbb5031608240d741ad823a002c5da8baf11b61cd45318b5f1752062e5da8bb1035a26141ca88950d4e0f7208ecba9174e04e408e872f175e002c0c58bb0835b06b45da41af94262ed45d8866d130a2d14448848502ed06b65d8862711462ab20d2cbb504460e520c8cbad00162ed40c885df176106460058ba9175e2eb408e8ba702722ec40c5c2a502fe2ed446d87cd130a2d141ca87c508b21c5422d846d04ba0f2c0ea887102fa209405541858b5a07e473481851669055e4f8875282832054210411d80162ed45d98a5717662d0c5d78bb1073619b450e8bf9131a1d8458e8803103102b658880ac81b705a440586d70415027e153837c806f060415288cd08421e82016c2a5118209da010c17f0219002e5d58baf0016008450988db07ae00b40078ba8805b00845d7800b005a063c2e18ba711b62ea415288d1130a2ec2016c021175e236c005802917522eac3928ba70e5e2ec43e685b7174e)))) (q (q (ReplayFast.packedGroup 6 0x2ecc28684111f8a353c3448ba91bda074c37f813d1cd2001c77982ff03f237642d68c3f0b56203c3ba8ba7027206045d88b450cda3d5c7ea828f016a0e047fa80131c4e00f40398bcf0c363bec3cf88b300de3d0c168877f06061b2409d822b026a15d47f68b470d963d7c7a58d67001200ba020c395176100f60f886fd02f900be64e80f280172ea45d88395176a002c43488ef0c9a02ac5da8a6f14da21a43368a0d130a2dcc12480b30dbe280c0d3859702be05c42344029848a23bc06e4013838e2eb2005cbb5000a069405a8560800f2ea45da8007042e1f343978ba6800f23740098bb300522e9c5d482a5176200f40698181000a02d45da8b450cda28740c58627130a29b453782bb1222181c3e280070166002c53d83e70f7900a65d88bb50e660e545368a6f016500765d380470251004e5da80ae80172ea41478413054a154c57d855509921b8c38b809508cd00265d48181174e015c119801e800b00240028b89176100260028bab001e2ea2002c00500122ebc3b68bb0801300245d5800b005e2ea40c08013000a304c020801d174e034c43c8473042a2eb43bd8b7500520a2c5888217174e034c1d982a91752060421881390932015422380f116c207dc0d881ab082e1024400401d8016085c5d58009005e304c10a821f043a00140098ba9008209c47fa8ef11e0e39a43448e2704da10b44078b231bda074c05e80511df6012c00e8baf0b52090c17f86a5045e2eb42e68e3d1faa01645d5800506562eba02ccfc500b237640408b350a86010c2e48bb080b321a40fd8bb080832ebc5d5800506562eca01cc77b16ea00a655d8b11149e20b200ecbab001600bc10a8005042e2eb40158bb080272ebc0028bb10eda2ebc0058bab001200bc0028039003a2ec43ad882915ce2bc402085c90b523c1c7348ef11a9e1a24713824305fe1a9410a826d085a203c591822f06da022407080511df6012c35c8dd90cda28747e288dd00262eb42e68e3d043a087c609897b03761cdc7ea80a50052359c7fa81df03d901063368a1d042a2eb410b85510aca25fc2fc84771026053c4e58ba90a2e19343c088711472032c5d3402b83c20102014c271175100765d7800517621db45d7800b042e2eac0178215000a004c5d8801d175a20845d38029015621c4015401d974e03bc2a580e508ae00e40048f071cd23bc43448e2704da10b44078b23043a087c60980d3003a3bec028804b00b210e427e818f0dde137c27a40599fea2ebc00485a91e0e39a47788d4f0d12002c0178e2704860bfc3528bab042a09b4216880f164608bc35c8005175a359c5d389d1143a199c7e288dd0b9a38f4609897b01862d5c7ea872b086207b42a18b350cbe2ea46ec81a908e500e65d78bab000a0caa015c0d300c9004e5d78bab000a0cac5d9400597522ec40028ff500122ebc02d85a91e0e39a47788689001600bc713824305fe1a945d5821504da10b44078b23045e2eb42e68e3d1826085c01c8fc5002600ac7c0809f1bb2038477d805100de01dc35f8a23031206342a18081166900ae0178ba701a611cc1458bab0016304c15287bd0706085c10a8bad176200e45d981810cda2ebc50e88dd00b608742c881ef02321cac2ea816b0bde124c1b6814f10522bd412b83bf040e00ac19d833c8027002c10b8bab001200bc6098215175a2ec401c8fc517662ebc50e80051fea016c7ab85a91e0e39a477886891c4e090c17f86a504da10b44078b23045e3f542088f430122004c0048e691756002c01782150d12389c136842d101e304c02d8217175a2e9c5d8803917663d0c04882a50cda2ebc0028ff511ba3d5c2d48f071de2090c17f86a5164608bc1c180d302321ef439585d502d618cc249882515ea05f4070891f00a21dfc7a58f5f0431004e7c08013039603847b6862310d22bd40fd81d102f10076005802f042a39a45d5807d0c1100165d4800b005e304c02d82171756002410a8bad043e2e9c10e8bb100722ecc7a184111cd21a24713826d085a203c5d785a91e0e3bc412182ff0d4a2c8c1178059013e03840378fc51df6014403b83031bb213f4336818f1eae173413882a51f02288c0b1800501d6207c00e802f0016085471e8e270101007659a85430cfa06347e48169101604847f486d70d1a3dac3f48bcd101a1bdc23a872b02320d341cb8393019e0982002cbb10016085c5d58009005e08545d6821f174e087401c8bb31f8a359c02c809f1bb21044609805b1e863d5c07080511e963d7c1388f811de23c1c7348d4f0d12389c136842d101e2c8c77d807714462ebc2d4824305fe1a94117806f0606058c00e851f054a07e40c785cd1c7a020c7e480a311ba26ec052800500aa02b2051c0db0b523c1c6f6829481072eac005802f042a2eb42e68e3d1c4e39a40048d4f031a27542a184bb166a029432f401d80b63d5c5d5800b005e08545d685cd1c7a389c6098e690012353c07680e501de12ec2a589d50cbe3f2459a81691016150c00e405997522ebc00485a91e0e39a47788d4f0d12002c0178e2704860bfc3528bab042a09b4216880f164608bc7ab8c1300b6085c5d6821f174e08745d8803917663d0c048814708223f546b384391f8a19b42e68e3d04e2147c7c087ff0d7e1b2402c800b042e2eac0178215175a2e9c5d880391766164421c846d0a3e) (q (ReplayFast.packedGroup 6 0x16443368051086203642318787002611cc4388511150229d453f876112f22b6408980ff102d00666b38bb1000a001c00785c51f02170c7fa868904da376420185dd1cd2203c06881810b7616cc6098f571e862ecc06280191e0e05bc215801b01b21cac0038591176623d42188fc51a9e1a241368dd9080617744078e3100a217345d8866d1e8600142bb80230a1a1fa45d18203040e00ec0ea815d02fa01a439f807880471adc35f81eb14461dfc07e86091602059c07d873f0c15007e1d38fc30389005e5d88bab16a62834336801713f1006e0628431054a16ec2d9859113120e241a680df00262134032825502010066205800d0919005e5468c8880132ec45d5866d00a2001c01180310b220024506889310d22ecc2188ba9001e005c10b80191312260c4c38747006d00665d5800700a200c45d8866d00460024434889317662ea40078017043a087c2c882a503de10c400280190e5618e41c4834d118227944268385020201ec5d984310a1a0a2c0db87590216049a00ccbb1175619b443482170b9623bc506897907b2181c288849d0c661d7430e809d052200ac09886dd133202cc0d08741000205cc3a58101009e0b2200bc2a5086216445d58355002e2c5c288838b029e23040d189e504ed00263448e2704da376420185dd000e00c42c88f57004601445d585cd176219b47a18fd5000a00644c48983130e2ea400782a50302019c73487ef01a2203c0048b53191201f410b80e1042a1c3434f8e3d085601fc008844b0f0e0bac26887450c8a00cc7fa8fc31bda02042d68b35004a3bf400d82bb133e016c05f8f6d10b23e047a5855f0381006e0508bb1141a0014306803500360f1c04e89290dee21c41b9899c80130a943f7859103de019c0c08bb31f8a1044218850d00b204642bc801f0e8e1d14004821701c23e0403b8ff500de1a7c16a842b0592072c006811680ff0b244f281dd17b501f600b810c806b2ec4506860d0036246a019c46f08c6029c25740198d12389c1368dd90806177400380310b223d5c0118bab1e862ec47ea80051752003c15281811cd207bc3f780d1101e00643958b5317663f1420884310a1a031402c801f02321d1424080e11f020e247fa869f13ca00d421584730f1a045c0e5828b18e201fc5e740198d12389c1368dd9080617740188bab1752003c734880f01a2001c15287ef03022ec40028a0d1eae008c33680511e863f544bc860710860d2c03b839b114e3bcc3ba842b00fa038410e805b1e0e322401e87bd019e279408786fb06223fd45d5839b1de62ec40188007141a19b41a58607054a164401180511faa00f4433886f0f7a034c06789e51f0227f41a68787006618e42318fc3003101fe28c837b03fd01f6210827910e200f203bc2a50fde16440f7818117663f1420884310a1a03142418745003e3fd47c08059042e038434f842b00b6045c0e58bcf00de0a2c0df406f979e080c01d84ea80b3005c010403d941a2eac33685110b2e02741934031976225ec5d4802300a22ec4003803111262ecc0268059042e087401e872b008501660188bb1171201345d482a5000e01444498bb30862008c13b819703260d3a021c119069a0e7c1d28064807b2ec45d5866d10d2172c506851116ae0f641b286330eba272c1488131013a1d2c03740378a2221b43ae80b2804b2ea40fc8117032a07940128efc80632ea45d88bab0cda01440038a0d171223bc01b8217009a0a943de8077000e23bc5d88b891752283401b80e11e861a24713826d1bda074c2ee80511756173471881f91bb216b403980c11cd2085471e8c3d166a3bf40ca8243060a1a7c215804d054a1ef409c821d043e17240118fd5000a104421887451fea00f43958b5303b23f140188f8103960464047834d1362019201ec007043a087c00284310e8a3fd428682151c7a060410b8bb1141a07e42e48bab0b9a19b47138fd51a9e14440b589790696210c01e814f06ea2a042a5805908ee3f14021854d1ace00fc167803480ef2ecc1fd8b5304821c344a380b3013901be07380b280cb21343c1405b801a185202ccd4f18ae359c165403197661434218828f00620b2431c807f0a6d00c614780c506cd00ae097813280472ec45d5866d00a2001c00289850f9a2d14011802b0b22283447787710c0e037c01885670aa2159457d80590bae21a42f4849d17662b24082405997520a9405381390302021a018c02b175600c45d88985141a2ea40c0871d02820ae2018c00f175100ae5d58bb100a21f34015402397562ec40288007130a01640188a0d004501665d587cd005501465d68007042a1cbc5d44023842a008c0ab82b8809b034c4f888ef0fc9012e2e280b08063003c5d44007800e2ed40188bab1762001c5da897f0732012c536804c80972e9c5d88007108e2eb45da897f00962d1400285470ad62cec10b8bad05422ecc2868ba90272059c1478093045a03240b2845305aa11ac24182df03a901365068a2d11de02cc501404b9762001c5168bb512fe0e6402583fb0166022a025cbb514ae1da2023c6170e6101064c68c54805f0c2c2714029819e0132009c9e504d205fa003c0071752003c5d54007800e2eaa005cba9030208cc4f280348013085c01e400797522ed400382170f9a1cbc5d34007976a2ec40208029000a002c5da804114ae) (ReplayFast.packedGroup 6 0x940b381af093e17da00ac2a503022eb43dd859501321a440ad88f700ba0ee40ea81bd010d004604f8bb500022ec44778a0d00962e9c1fb8a5d000e2ea400185b30b76304c0c0866d000a293c5a9881d14fe29f4306802b176a164406c8afb0a2211c41df859e8007027c5da8ba9176219b40038bb3149e00245d38003037202cc438824102a60832001cbb117662d4c04f8bb500021714336800300322d5a001cba9013e2ed45d3800300ae002a001cd6717522e9c15280071766293c25e8fc3013e2ed400085c51f02304c7348ded1bb216b403986890dfe07e4024880f03022ec4506813d1e863c1c01888ef009603dc52e8727005e0fdc7ab8ef314622c8c01585cd002238f460f801b160201443f886bf002a3d7c0a48a23004a058c047800280172ea40c0800511de29740058307004500560028d4f0112035461840119752165404c869111ee0eac0b38635093e017c03a400380ca2754115818300ed0006000809f000e293c5d9800300222ed4002808b1752000404f8007149e2ecc02c8ba6802300140068ba6800723bc3448ded00e61bfc09e8dd90b5a2ea40fc80491cd2203c0188f071762027c0008715000e299453380b3149e2ecc00185cd176a3d0c71382ad0c36045c3548011042a38f40408b35011230e400a8ba71ace007c152821f043a00145d9850d0302034c44f8383051e104c3de82c90322165c16a869d090e02e400e86d903a9007e7c087e5000e00045278fc5013e37b45d48f431762353c7ab8f5f02920c0c03740119752000404f8007149e2ecc02c8ba680072ed45d48181175a08542a083d5176a085434280110ca5000604f8ba9009e00045d38bb5000a003404580588003013c04f8bb517522e9c1528bb1141a19b4003805b042e0874000897b009a24143de829117221cac021400180023e045d88ded1a9e37642d680730d121bfc5d481f9009204f4734880f060a027c5d38e27055a186c34f80531c7a02045d685cd166a01ac7a181171e0e30e400a807100b6085c0298bad000a013c286809f176a2ea40c08ba7176228343368b530012322400181f100d2020c2754003976237b46a78dd90b5a01cc34486ff175207e4024813d1cd2203c182809f176a2e9c71382ad0c361a7c0298e3d01022eb42e68b3500d63d0c08b8f0718720054000801f1eae05147c08a23074e02247af805b042e00dc00384bd1ace16bc48f803f000619f40b6868d00f101c67e286bf0112359c7ab8f5f028a01be511807f00cf275406b800280b72ea404f8ba700b2013a029c04f17522e9c04f8bb503022ec4314854107aa0584067843f0ca5013e04f8bb500a600145d3805b001a2ea4152804f0fde08741db8bb1176600041a68ba90302007c011c5910045016e7348ded1a9e37642d680730d121bfc5d481f90092203c04f8bb5174e389c156861b009e173402982151c7a020459a806b000e2ecc25e8fc3027a0c1434f8d6700023e047a18bb11e0e045c044801f18723d5c00a81451ebe1afc511816300ca0bdc012811f00de02540c14053813e2ed45d98bb100122ea40c08ba7009e09e443880a113121644033807c809f2ea404f8ba700562ed2011c2ed175214a415280530836008a00ac04f159e016a000c09f176a2ea40c08bb10cda001c0028ba7054a034c038828f0e3a1fbc3de8bad0592085c000801516a609040508c89102e083200ac38f0cda001c0028bb30a1a27a416a8015091e1f7a050cbb1141a19b45a984c70696322401e409f97622ea400385df175a298c314872f174d000e0fc8dd91cd2389c0014095800608e44ea4045966a0222001cf5713aa19447b58f6d179a19f44f080030089024e106800681232ec4506866d130e181c1a588690cda1f2c0488765103e1fe2048ca0d0d5a0ffc21a408f8cda141c418880d177a0272045c21d043e123203dc183030e019403d822a81133c1c088407f97663f1403f4087941a165c370887107d1020e243806280ff060c0c3806505ee01ee08f841100dd01e606381c8800f001c5d3407780de047a00ac011002a291a039c68903a62ea2037cfed041d01ae77e879e80cb3fd4091405b8956051a028c42b028d013e25586b8809330fc2d5404586d600fa009c5c3002500de5488baa806b07ec5d5403395e60812018c30502dd00be2e280f880572eb410a872e804b04e45d4402380d6111c0248360803f0fec5a988ef0fca19b4644401b9a9e100c2d68c3f1c8e00142d380fd107e0c5200cc9bf0691005e47c8bb1141a290433188388027110c017400997622d4c4c18a8c800f00240098ba911de001c5d885c501ba001450685c3182601444498bb308622eac434866d0a1a006c00b80d90e5614443ae87a30f6e1ee43988ad90d6202cc0a8817512f1005e5d588691762224c4c287cd0a921dc42f484768027001c00486891c4e09b40288bab0b9a2ec43368f431faa376420185dd1c622ea40fc8013000e00245d885c50161004e7ab800f1cd2170c2e2818101a2203c7fa8f81141a23bc0098bb1141a06041528591130a156c2ae819d0ee2037c12c8139008a021a009c01916a6005c4c18c8913f6289c5188ded027216b40398b010d3e009421581470026055404e88670295004e0098ded1e862ec43bf8145179e045478340139312288c00f8bb117562d4c00385c31826))) (q (q (ReplayFast.packedGroup 5 0x2ab4130896910e20f442cd8701057601b411b8bb300c207540428487036a1b74054847b099a04aa008cbb50002001c1fe898502ed003e2c88bab17520004002800f0b86004400a831706220b240108ba6802b00045d485c307b600465d98bab1752003c00880010332170c0028bb1002e0c5c18882c90282005427788c4802f000400284ff1752170c163401597562ec45a9866d141a0d2c3038ab700790046000801109de2eac5d4800f175a00042e18199000a00442d1829f042a13a404b888d06be06ac0a1401180022ea42e1800509fe0b1a000c0011755002e506897b13f90006000800b17122ec2006cbb1000e2d4c01c81f4801700040078ba880132ed43b48958800701045da40018002001c0048bad01c6000c35686b108aa0b340034003976200040048bad000e038c50688ef008e044c4fc8bb1141a00043988487000e00245d685df176a2ea45d382a5000600142e280d30706104c00580570612287c04589e905ce00b2005c0071762038c5068047022619b4434809d138200cc58888ef14ee280c532845514622fbc62280910cba00d404d8b4b03b620ec3c188bb08ca01544b2808c801300040058003176228344778047000e002433d80dd106e11543c880928017001c35686b11622115433840098cea001a001cbb1006621a433680071766293c5a98aef0ed600242fe80030d5a1ac4588878880072ecc5778007149e2ec450689c1013a10dc1a28b0f027e2b7c53b8791002d000604f8bb500022ec4001800b17522e9c15280050302003402b85b90919002e0258f571bda353c6ec85ad00e61a2437f8ba903f2012409e8e69101e0c1404f8bb50002002c4f88ba71c4e0ab430d869f1ace1ac435680030b8a3e047a18bb11e0e045c0a2805114460e9c0088ba9013e2ed40008c13001627c45d38bb10d5a001c3588455041a23bc58881b910e2000c3368015035e209400c80df1312260c06c8137124100665d380990b2a2ea41bf850b00aa075c05d890309e6006200ac72f174d00465d68e3d0b9a00440c28fc5011201ec7af806680232ec43368b5300122f6a005c09f176a00045d88ba700222ea40258057001500465d38003013e2ed400085c51f0216cc2dd8c131cd237b46ec85ad00e61a2437f8ba903f201244078bb1141a04f43368f43006223bc02582b914ba00bc1fb8f5700223f1400a85cd00362ec404f8bb50002304c5d3804b141a23bc52e802f07ee001c2ca80990d2223dc00c83aa803738f460f8b01022e014435f801b000a14340c08f6d0406268410384870076018c0348bce80371dfc511807b13aa389c7af8081008900665d482a50302) (ReplayFast.packedGroup 2 0x34164835f00122eca005c215174e2ea415280010332170c0018bb1084228b40058bb100062e245ee40098002097c002400397622eac5d38007001e2ed4531823d175a02640018b450cda000400284ff031e0a840088009034a28344c288ef0c5210843588999061a1f642f580df09da16f42da84f10336)) (q (ReplayFast.packedGroup 1 0x8a4003400180020014009800b175a2ea45d38bab000e2ec40018227145a25ec00080050052231c15281990b8601344778b111712041c3bb87ef033e) (ReplayFast.packedGroup 0 0x2eac00080271751000600180011756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008000000040006000000000000080009000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008000000040006000000000000080009000000810200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000040006000000000000080009000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 84, 87, 103, 157, 158, 174, 207, 219, 235, 250] 0x400080008008000000040006000000000000080009000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
