import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f478881)) (.fork (leaf 0x1de2bc5382f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbbd702de)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd9dac248)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x19222424809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xcad8e240)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x18622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de39c678c7)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1288a0)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x73066)) (.fork (leaf 0x1e22c457891) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc357f2fc)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021e43b875) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdfdb824c)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b23544c859)) (.fork (leaf 0xe618c29833) (leaf 0x106e06262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xd259d338)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19626c45883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc558a7) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xeb5cf252)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c698c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbfd782ee)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45a899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f821) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xdcdb224a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b899)) (.fork (leaf 0xea1cc31833) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xced96242)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc6d8d3)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22a452889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe7dc8250)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21bc3582f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d4598a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc758723e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe2dbe37a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4346)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c71867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12b826)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac2582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee39c63867)) (.fork (leaf 0x1a224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbdd742e6)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdbdb024a)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1c23646b899)) (.fork (leaf 0x1021c437869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec59893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x121892)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1d239471865)) (.fork (leaf 0x13224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722a453889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe6dc6250)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 3 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee35c69897)) (.fork (leaf 0xda1ac2682d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d4598a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11f80e)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2ec5583b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12781e)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd45a1246)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2c45782f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xed5d3254)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5b036)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13625c49883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45a899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c629c51883) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12689c)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc31833) (leaf 0x105603262))) (.fork (.fork (leaf 0x107145) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2d452895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140850))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd0d9a244)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239462865)) (.fork (leaf 0x15623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe95cb252)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1de1bc35867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x18620c21803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x120810)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xe3dc037e)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xda1ac2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd7da8248)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de39c718a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf15db256)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023e478881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xbcd722e2)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d432855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x20238440861)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f899) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x12589a)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x108a0f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xcbd9031e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3a4728e3)) (.fork (leaf 0x18624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1a233c668cb)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5250)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1da1b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x79072)) (.fork (leaf 0x1e22c457831) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xc4581300)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5589b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe05b9370)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e61cc31833) (leaf 0x132834))) (.fork (.fork (leaf 0x101147) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x123816)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12a8a4)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13625449883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xc0d7a2f2)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdd5b324a)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61d439853) (leaf 0x131832))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722d452895) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x122814)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3a472865)) (.fork (leaf 0x11e23445883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d22c454889) (leaf 0x14685c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x129822)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12620c09803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc7d8830e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3783f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x107151) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe35bf37c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x124818)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xf05d9256)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a228448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x11d88a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf21dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b124a)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021c437831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2cc52895) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xcdd94242)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da39471865)) (.fork (leaf 0x19224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1be36c6b8d3)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622a452889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe75c7250)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x640a813024043084)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc658523e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f43a85d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e29c4b837) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be2844f81f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd55a3246)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239c718c7)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xee5d53a8)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43582d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x6a054)) (.fork (leaf 0x1822c457891) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc2d7e23c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1dc33837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45a839) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c62cc51883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b724c)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235464859)) (.fork (leaf 0x1e61dc39853) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0xda19416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd1d9c244)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea39462865)) (.fork (leaf 0x15623c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xea5cd252)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1322240c809)) (.fork (leaf 0x1762dc598a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc9d8c240)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0x12622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1f62ec598ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe45c1380)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd8daa248)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc70881)) (.fork (leaf 0x1de2bc5388f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf25dd256)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1ac3184b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbc5712e0)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e638c59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12581a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca12422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xcb58f240)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x10d1e3)) (.fork (leaf 0x14624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xe5dc4250)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c69897)) (.fork (leaf 0xda1ac3282d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7506a)) (.fork (leaf 0x1622bc48831) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc3d802fe)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b869) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2f45d83b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe05b924c)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61cc31853) (leaf 0x107607262))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xd2d9e33a)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb355f2bc)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1622bc5588f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12a824)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 13 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c69897)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4f01e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x12e25449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a839) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f821) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xdcdb2362)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xea1cc29833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1722844c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xcf597242)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1922a444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1722c454889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc838e)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc35867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11620c05803)) (.fork (leaf 0x1762d459893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xc758730c)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021fc3785f) (leaf 0x114621440))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf24e)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd212422809) (leaf 0x20230440841)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd65a5348)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4788b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11b806)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac4782f) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12b8a6)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd618c2582b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11d80a)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108175) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde1ac33863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xdbdb035e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1c23646b859)) (.fork (leaf 0x1021c437851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722d459895) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xcd593242)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1da394718a5)) (.fork (leaf 0x15224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x108153) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22a453889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe6dc638a)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b43282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e2d459893) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x11f88e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x202384688a1)) (.fork (leaf 0x102a03) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12789e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd4da2246)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb5563234)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xeddd4254)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b435865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5d03a)) (.fork (leaf 0x1622bc54831) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e88c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc39837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d44c839) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c62ac51883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd219422825) (leaf 0xdedb624c)) (leaf 0x1de33c658c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10915f) (leaf 0xd159b244)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239452865)) (.fork (leaf 0x13623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xb155b2b4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe9dcc252)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12222408809)) (.fork (leaf 0x1e62d459893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x120890)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e639471863)) (.fork (leaf 0x20220430841) (leaf 0x115623444))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da394668c5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe45c124e)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63cc71873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd85a9248)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de39c71867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb956b236)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc78881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf1ddc256)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3182b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023c470881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c53867)) (.fork (leaf 0x16224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xbd5732e4)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ea1d432855) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xda1ac32863)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdb5af24a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x10a16f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x121812)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d2394718a5)) (.fork (leaf 0x18628c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1b235c6a8d3)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622a453889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5388)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc4d82302)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e434859) (leaf 0x13583a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe0dba24c)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xda1ac1682b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x123896)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c45788f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xecdd2254)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be3646b897)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5a034)) (.fork (leaf 0x1822c4578a9) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16625449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc157b2f4)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722d454839) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15629c51883) (leaf 0x143856))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xdd5b3364)) (leaf 0x1de344678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61d439833) (leaf 0x1318b2))) (.fork (.fork (leaf 0x102145) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x122894)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d2394628a5)) (.fork (leaf 0x13623445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ee3cc738e3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22e454889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1298a2)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa611421803) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459833) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc8589310)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xe3dc024e)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba16c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe619431843) (leaf 0x124898)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de39c718c7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb8569236)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5388f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xf0dda256)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x87)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xbf57723a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023c440871)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c48821) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c64859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xce595242)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea394718c5)) (.fork (leaf 0x15226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c738c)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee35c63897)) (.fork (leaf 0xe21bc3584f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d459833) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc6d8623e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f62f45d83b) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f636c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141852))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239c718a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb6565234)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x15e2ac5382f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xeedd63aa)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1b435865) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x72064)) (.fork (leaf 0x1822c457831) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a626c49883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xc357f23c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xdf5b736c)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61dc39833) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10c15f) (leaf 0xd1d9c336)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15626c45883) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762bc5582b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xeadce252)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xca58d240)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x14622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1be35c678c7)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x128820)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd95ab248)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xba56d236)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e29c4782f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x102169) (leaf 0x12c828)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca450f43059442243456b891085d7270417542e185c2286217ec2d110610be6318859e85b7273c16d42f59cfa121c73f42f392ae1032176c7ad15321eaa175c73f10610ba63c68ac50f150b9674681b11d1d0b8e324864702e90b864e182db8b7e19ba168c7e505a10b663688ab70dad0b463f18174859f1ecc3da8a30859b040c0bc42cb8e6e1e8a164c3af14ea0ec2161c15702f1076664881d919250ad63d28ac50f450ace392899911c10ac60f78a1a828b051450e42af944209f40f241eb83d6286a155ca190c82270c337429b8fd205d2149c641144901de03b854314310a461b7837503ca2892036c06d0a562872147c831027220da146c99d130d0a2e2dd860885131cec418428790722b0c41b428593821f2c41842838d1e09ea140c7a715821eaa13fca25131a2b444c4427d917a22fc0ba427b8f6e1ec40bc42799382289213bc49b13a62862137c84104dd09d643e8877146109ce19d832304e30b0c1628172828b0514404826f908a05e2136c5bb117e167a135c61315521832134c0e501ce05da133c7c90f9a05d2132c3751176287a131c355108220ea0a2ca1d100a0514404425f85760adc0b9425d94220d0c059c0690165096616082bf02e5095e7568ebc8387070c67a4255838633ca129c1c319e109160e18cee8483070c67640cd819a302a11ec0cd181108ee0668c06847303346024237819a300a0dcc1b917f908d60dc8bfa846706e45fc422f83722fda116c1b917e906f60de8be0845706f45ef4229837a2f72113c1bd17b5087e0de8bd8843b074c5bf420d83a62df2105c1d316f507e60e98b7883eb07145ae41cb83962d320f4c1cb169507360e68b3e83c3073459e41c1965e07840e08b2083cf078458e41e59442270439f890a83c70cd419141d78c262a6430841cf8b16163451841c98e4224743aa41c782fe149c3ea8520838733a40008cea837f01a403241bd97aa060c5eb41b997e22fcc0dac5c3144103365ff8187180103065d480c11755002e0058bbb17522eac0da800b03a2074c5dd80cd16de2dfc5c8800b177a2e645d141b5970629645c240cd97562ea45b28a4d16cd002e0f180cd03a62e040e88b73039e2d8c0e58b53037a06e40df81c3038e06d40058ebb1d722b8a005c00b15e106d60da8afe838f071c58441c383862c5a0dfc1bf164d06e60dc8b36837b07245a240cd83a607440e281cb039a2e545cb8b83170a2dfc5b78b7116ca2d9c5af8b4d167e03340e081bd163e2c8458d8b0f00fe2c32066cb2f16522cac06681d683c72e645d341e183c22c2c0bd8b0c83c306f458741d78ade284a0e9cb75030a2dda0e8c1c5039e2d820e2c1d103a607140e081bd16622ccc5958b1f16422c6c587807d1619074e0e68b4083a3072c5a741cf839e07340e48b42839f072c5a841cd9672000c59d41cb968e05fc5a441c98372071459a41b9837e06e459241bf838606fc58a41c3838e070c58341c7838e072475c8eb715c107260058aee838f06d457e41c58372070459141b9837e06e458941bf838606fc58241c38386071475b8eb515bd07160058aec838706d457d41c1837206f458841b9837e06e458141bf837e070475a8eb315b907060058aea837f06d457c41bd83722c040de81bf1d623abc56c41bf80162b9a0dec1b515e906e60dc81bd1d663ac456d41bd80162ba20dccaf7036b2834579400b94122b92004c009152a002a0d9c0091526002a0d8c0091522002a0c6c009151e002a0c4c009150a002a003c00914e6002a002c0051482001a0c3c005147e001a0c2c005147a001a001c0051476001a000c0011472000a0c1c001146e000a0bfc001146a000a0bdc0011466000a0bcca0f141628b20bbca0d141228aa0baca0b141e28a20b9ca09141a289a0b4c00b13fe00220b3c00b13fa00220b2c00b13f600220b1c00b13f200220b0c9f50015057e4eb800a82bb258c005415b92ba002a0acc8ab0015055e3a9800682ab1d4400341538e9e001a0a2c74b000d04f63a3800682731d14003412f8e86001a096c711000504ae386800282531c2c00141278e0e002a092c5d7000d048e2ea80068243174c003411d8ba2001a08dc5cd000d044e2e58006821b172400341098b8e001a083c599000504162ca80028207155400341018aa2001a07cc54b000d03de2a4800681e7151c00340f18a8a001a06cc5190005035e28b800281ab145400140d38a26000a068c50f000d033e28680068197142c00340c98a12001a063c507000d03162828006817f140c00340b18a02001a057c4ff000d027e27e8006810b1384001408389ba000a040c4db000501fe26b800280fb1354001407b800e134c0024079800e13440024071800e133c002406f800e13340024067800e132c0024063800e132400240618006131c000405f80061314000405d80061304000405b800612fc0004059800612f400040578966002202ac4a50011014e251800880a3112c004404f88920022026c3610011012e13b8004809309cc002403b847a000201cc239000100de096800480530424000402580c20002011c05f000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1d403244bd943627a4197414d814a067410a814d03ed06b60d081ac839300140e4426d830609b225dc61b032a2f045df858907e603d450841c78aca18cc0e344b98a52061434c885f0ab1036e06d80de85930b2450f42d985b2286a043c185010d11c62388a2488d311a4512447388e6289225bc677143112d63308a16896719d450c44b18ce22862257c0070e110bbe1778a1c895b000438944ab91c6287a254c90d1441129e48a8a20894b243c51041b18362276a251c0050ea912864858a20893f244c51041b3836612ba05bc0b7142112763678a1a893706142ac44999016287224bc807143908fe000823e8927202450e4189831222b21d5c3ab143d12460c1810a85e30bc450e42f785ee2872246c1870bb1122e0bf8064817702ec50840b5816a284205cc0b91421009e0bd802687670ecc50f43af875e287a1d6c3ad143d0ec61d88a1e82db05b450a416f82de28520b8c1711429105620a8a22881f103c51144138826288a208c411144512260c1859e8463001c1184485882e288a241c8e5143d12064738a1e88df23a450f446d836627c2235c9891449119e4c68a24801300244fb445f930a289222ec6d51435116e46f8a1e88b3263c51244579316289222ac9871449114e2358a2483e307c450d41f383e6286a227c57d142511360bf85208897160450944498aee284a222c57f142511062bc8a1288731b5c50d44098af6284a114c6d11435082e3668a1a839b002425c4035806a2852048c22901222f245e58bc1177e2e6450880ed17522ebc5ce81cd170602745c2409184162ea42048a1117322e740e68b8301222e1221bc21503ed10d650d86cf155a1b4a0b5c16b1429028605180a102e510ce19f887b06490a1639f8284885b27a419042b38566287a212c37302e5037606e8a12883305ec3ad84f709c5103620a8a2287cf0f9c596420b84162eca17ac2f51d05102e17a8e808813082c5da43df87be2d621ecc3d916d1101650e8725110e2012201ca1d067e1c9440642ad9ab20ab46ad440199221a1464943ff9b56211c6d643fd80ea225450943f784be0ce419443f38c4606640bc83f1800a05da1f7cccf03a233321f6cc9f194232446498c8514e231f21f5cd590f72356a1f4c66f14310f461908a5306550d4637786cc865f158c36642ff92a22882110c529110e09ec1e88178843302940fb420d932e265451841f5908620fc51841ed865e0d2419541d3887e04dc20c41d18de6286c10c822114321bec50941c5943607f41b241bd943607f40f681a9835606a40b941b9869e0d4450980cf8a7e15da066c5bf0c11031606280cf0f15030617f8847143902f60bd84e280170fa41f580cd0372072c5f781bd041a07d400581c503a2074c5e88bbf17a62e0c5cc80bd17062efc5aa80a7142102f65ae8b7101822e145c18bc1177e2d945b380bd0ad6284a060cb7f16da2df45c98ba301822eda0fac1f5171a2e645d0420d973208345d18bb900162f4a1f5c14318310fa660e8c2a8457050c60b41cb84560fa41058bb9039608345d243e9979e082c5d98ba917562f345e08a5b177d082e0e58b99174107360e08b88839707040fa8b8e8383082c1f483eb039607341f381c087d70f7c5ad43e987b22daa1f3cb2909f62caa1f2ccdb000e33721f1cd15000a345a1aac3e3142637941aa8de687c737944518de6877f0efc50f8e551286394a1dfce530722395217ac2f51cfe0edc73e42f5943e0bd473f83bf1cf90bd617a8a2487c33a740d98e9e843b3a940048ea6841b07d45c9821d07b207445b741f5841a0f841ef81f487c30f645b643df96aa285c5ab806d1421050e6068a15181e050c51143dd9a0e1d0468443db943216fc374867687b32d9403b8b6687af354c6b38d691ab2356c6a68a7f1a890f56512899b0c5a26321e9c72310190f4638f8794879f22144418a30879b285c4ce86608237285c06881790236048433043cb8c1a0f14068817887930f0c34882ce878f200c50e419b833628ba1e2c609021218321e1c6950d3209ea1e0c6f70b7218221dfc481076e287a1dec46f14490eee509856307731bbc2bb43b7935e285a1daca23085204ec20743a9811e284a04bc093012e05ca1d3c389070e05ca1d1c41d084e28ba1d0ca130af603cc2bb439f900a28721cec47f06de11d21cdc8e1143d0e6641d82c310610e5e71b89211c710e4e30e8a3087231094511438d9446103a0f7ca1b043604cc0f743859112225c518426584ca103a1c1c26506c1077e64881df19250a6e3f5829a87031d7c0ba437f924a28c217ace7d1cfe0bd44cf8a1c86fb311462d437b8e760db641d8a9d1069037e06f8a1286d7203450e43698e7e253c15a436790762a7c41c436583da286a1b1ca23081a2a1c2084361881a288a0c6ce67031a39a21afca6d03d90b0e07c82c286a71cec48543459c6e38e4495892d02f10bf639f89c105f90386509822301c10d060708a12866b05e438f880c8663225414340db9426292c06d431f93122adc4c7431d864a2a04190407780ee1504509431b9afa364a18ccdf3031237d2186ce8906190c5e3928a1e862b2a0c23843138cf22862188c36f08d50c3e3ee87e706410b961728e92861b0b94748430b925228c2184c9bb136628c2183c911144106b650c81ad0612285a128c251060d0c2633f8678860f)) (q (ReplayFast.packedGroup 6 0x14dc2ec460786720c8a302c7210f21180e70e86019c5e38fa2fec34f07a1030606081768bf714ac1ef82e509be08ac186821c83df07bc50d45f9854a0f420f7c1fd03dd06b60d08a190ba22a7c0d645f58d0205e22f9cc6f190915662ac8a228be31e3c55c87908bdf149c22645ed89f20da2166ca130a7e20dc14782cd089d17a6294880e8bcb1a0429b84b28baf284c44e85d68bc300040ba45d984de05e4398883a8baf284c29f84f9089117561cd811d08dd07c650d81eb14ca07c22e9c4e50179174650c85b30cfe12da2e7c125022612da2e6c44b153a102219ac72501931e340648794828b28740a2826f0a520cd22e5c26f02f21c7c24c45c9944604fc2e3ca2308460e320d6c1a1035a28622e2c42303a5170e50e8725135a0e7a2e0c53b089916de276860d0196102225ac527096916be217841b090906b62d981ac8b5b28642df853f139e0fa21dbc9b1076e28722d5ca1d0a52150a2d4ca1f0ae615ea299c5331431167e50e89ad0809167604a809902e5166e17f843f0f4516660ba8593017915ae2db84b6890f0684243454988fe15aa07fc27b0d16152207ec0ff01fa28ba2cbc5df027e082a2cac94f0199164e2ee85db02e916462ef840e8b1b04ec0b945838f461e9c09783ca8b03287429389ad0a8515fe50f89ad0e4a12aa2a1ca1d0e4a150a2bec17904f61ccc3d6457b943e11bc24087210b4e05e22bcc8b1116605d22bbc71b095914ce299868106262aac2594569916215a2243c09b090d15ce48e891f02f115c638d84c48ad70edc22a45698e3a13122acc40f14d21212212c3710849155e0158099026a009a2aac4690aa7069c0d281728493092411f411f823e1242243c21303fa04cc0fb43b7876e121c50f4551805a052c013454f8ab611321a3c347110e28722a6c8b7117205d22a5c62d142d1526167868704f5151e45b85458e6e12b22a1ca1d10f60e7a2a0ca1b0bba159c10540b5942202ec52480b48a5f385471442539c0e376c129452d9b62371226dcd871b4113666c38d9a89af357c6ba41f983f2352226acd351a910f9669a8d4e87c70f941f144d3992e32b2268cc971965133e6358c8087e731ac6434237846e316a0a1c143186d0fbe6108c3687c3050c61843dd984230c2120c23309b63582119c1f907de352a0fcc3dd03f208cc1208cfe87bb0f7469b41f987c207e426c8cc487c30efc26b8cae877f0d7426a8c9886bb0d642698c8286b30d642688c6c86b308dc2678c5c846f08b411b8c46845b050c1168c32837f05fc0098259037d050e10f81431845024e44f835880cb05fc0498069033e01921adc61b032a0fca17cca1b0bba1bbc2af86cc85eb176c45981830b76169417c41e786ba0d6a0e0c1c1175e079c1f08bc6843f070410f83bf176106360c682f489bb137417a44e1831a1382295c4dd09c1149671a8e448a4338cc722451f9c6a390a28ece331c85146e7078e228a33383c71045179ba20d5228acda91b7d144e6d38dbe8a2336a46de450f9b4e36f2286cd7d1b29142e6bf8d928a1335546b545079aae35aa282cd571ad9140e1228d40838732e40e145019976070a27fcc8f194513f66468ca289cf323c652423d98c631da005c00b18a508d60058c50838308d40e08b8a846b2e1c5cf421d9d2a0872115ce951d3502460488c3a83d3024461c400b8122002c61e41cb83d23092048c4e7045608f411a809103962fb2273c1e91851138e0f48c26843b3a6410e42e59d160b9217ace7b05e9138673c82f4881739dc20544df9cea102a0c6ce5103191376727818c87cf39341f343df9c960f9a1ecce4907bd0d566f183d884ab378412a43199bbe0c641aa8dec86330c646fd44db9a8e0fbe1ee8d32848b3414122423b9a0608ea11ccd0104710f8e67e823287bb09041f783e319f60f7468543e387c634621f7cd231a4d070e66581c2845f33241174227998e089a1f2ccc303f1090626c824107ca33041f78cd087cb0f9466f44d99956135e64a84d598fe134e63484d198b2133e6218237985e08b60a18c1e843f2f140f3414387c2050c11b822d17ce2f0c10f4143828630421f0cbad077f2e1c5cd41e19636078212bcb1903c1087612b821d07c23a8a10ec21d1d55095e12b83bf07c23a821dfc21d1d5106360c68e65077e396a0c6c18d1cdd0f9e1f38e63077e39621f3c18d1cd90f7e1ef8e61077e395a1efc18d1cd50f661ec83551be10f6618c8dfe84ab09541aa8dee84ab0c646fe425384a60d546f54253863237e2122c24504a60f74689425387c63482122cd231a5d08ee11d824507ba3442122c3e31a3d08ee6918d2c847308e411d83dd1a1d08ee1f18d1c8473348c6954233846608e41ee8d0c84730f8c68d42339a4634a20e1c1c304660fbc66c423387ca339a117c255045e0fbc66b422f87ca3392113c253044e0fbc66a422787ca338a0fcc24503f20fbc66941f987ca33820f4c1e9047602445f5823283d3050c60a41e783ce08e4117822717d1079e0a18c1283c307e41ec83df03d207840f383e6899b16a450b437594420dd445a8a1e8997397417f8e5e899322e42d2863909110e4e421883f072609ba263ca130dce15ec093860a8217060c0a3811f0215131600087630e721c4a261ca1b027e0712201c3390805130619c8a1d1332100a197ca1b0dde0cba25fc17f0112) (q (ReplayFast.packedGroup 6 0x1b3e3678a1e8d131a2451041ad834606b22aec7c70a4e15723aec7d30eb91a9604586a48eff253c51046df8eae1b7a34ac6951449151e3f185468a9f18cc293854e8ae322c42b8441785fe105a0dfc00d037d04d6020813480070fec0014493892628722b4c7d10ad10fbe27183ee8eeb284c03980dc896312c450c4773938211623b8c89d14251d9e4ce84568ebb27a438447558e4a26b44074753827e28523a8ca250f96270434a427f938209fa3a7ca230e9b1084207474b9b9a09523a4c4f90c110de61bc8a1e8e8f011401347458f96271441b47438f9628921bcc5730b4e12aa1bbc37706f205ca3a0c34f0659027604e8a108a2f145c28c4135811604d4220473d872e2882397c22d0df60df40c88c2c86070c0c1ff8a1c8e5b284c06e8a4706811bd66da83198dea372418c472b8c7e18f40ba43039b560c0c6d64729803e007407a8a108e4f0d14510452d9ab229fc6ad42538a5a094a1c0c76107011c5e509889908910ede1db8a16816f02dc5084715943231ec2008603990a326a10fca111732087a0efc6f30c0507660ef81d9145d021e13480868e2716d44a7860b155a183a16dc2db14311c463ed87df02e9053e0a7800d005a1c4220fca1b13d205d417185650415106e20f841a87db32841f68c7b19091c460b98097004d1c3e64886971925133613e84cc822f045c50a40898112022c0b9400387f228840bb892b00051c363798e1c88db1b744a0846c85e3159c2b28174849b287412682f085ef224441842f1943a0bdc52482f08e171bac1f444a59442129c55484a4807f00fc06d406d80da28420b5ca15085205aa2a0c54114351c2631a899d13211c1e32089c3132105ae019816a8007000c0bc47058e7612b2381c99b13211c0644883688d771d7c2bb46b9929e0792332c17504fa1cec3af84ac8a831ba42a045cb915e13364e08990822f045c2668a1e8b830fac6b1415386720af419140c98f2a03240a981788abb15742e041a38b96068c50c41999436026c34f4195987e31040ca819902ed198e27c84088bf703a40758a2e8623289423f8310843f070410f86b1175108de12f860683c31ae46168a1103c22e6460e82368997132c2fd44dd8996137228bc6630a2d094e35d866304a50f6626583d88633198c18c44e38d72138a1f1c66107c508e63308238877f1ae433283bf196508ee330823a8a07198428141cb8d72072a0a1c6650d72050a048c6b9012108ce35c86610cca08ca0fcc6650d7219840fc435d8d7219941ae42418cca1ae433082411ae90f8633286b907c11bfe33286b9077e32b237dc6b90cca08da116c6b90cca08b210fc6b90cca087a0e0c6b90cca07021acc6b90cca0d64643423d801608f2295c4cb0a550636265818c89c3132c27043e789960f9a1efc4cb07bd146e35d851a8a331aec28c42558cc609521aac6631ba60d5237ac6bb1c151bce35d8e0c84a31c9c1288a1c86a30d4450d46ed942a04fc51146e787da319463746978d361a5c0bc46e192a20d8205bc0b9148602da36fc7390cdd124e24b8ab909251a564cc86948db3284c04780dc8daf288c21f814b06c11b5627c894f0f4501b60368a168da714dc41a46d19432270c2df84b68d9f22bc2b984808d9b05e439683988d8f286c0a4821303e51b0e3b286c1912221d235fc2ad1a9a34c469c44b189622abc1f4462f8eae1d6c0ba45cb8c5e285a11ac921144107a644f88910639002e35c823503d230b435e85cb001507a60f4800a8d7b064460d46bb944638041ba8e028d732f8c35c8be317ca045c50a46b9943e13345f2466583c22842330c6610cca2872331c6631421172e0e580908437172c50e41339436023410d813283df286c04681ee8d671ea41e2827a8ac3158427980bc8d632f040768bbe827b04f424f46af8082226450946ad943e1c843ca815508b51aae19c832c81ab035403f81748d5315742b081748bcb179450c46a580861102351c9c513a611ca220c02b004d02c605880cb08811a8603f807d0891113e22780af089115ee50f81790af61c840aa87948b0f1cfc48b439192860e4450f402f805e009a09ec13d094111d623b84748b0b161c2c28a308d3f286c0fe813f05611a76511813f0d33108c207460584f618140bc4695915e11aa032c07500c9106e20d8a2e8c8b286c10986448c7720c431d883b01f205e2349c9c50a7e20c212bc27b0f5907065cc81c083c3095c01a81e08be309ec2f8468d9a7235320c8cc3f03223102345c53b02e91a262da849f02461842343c8450a6a20da33cce191c5519de115821c8cbb03342df865c8ceb30fc3118c408ce7319c6374121943216cc3088121062519c650c85b3096e048430844b384d2037a086c4b3021a0fa2080c36b02020e7a337c719095919b60ce819f02e5021e03980868cd71e9c55f87a88267286c0fe8133056119a608681250609199e61f861b1881199667b825119f1198e6ea83471bad198667b872719f1197e41d80f9106108066488697192507ee10081fb145d197605886108caf13e4509456b8b4e247c22d40fb943219fc2b540f597822efc07a80fb02ed193e24481748c9b05e413787311079192e6d18db88c8b05240f54643808a155a130c261047d18ee398883b02a61eb2309c6130c7309bc41b404f809e28ba30ac27b02f21cc43d64613953e) (ReplayFast.packedGroup 6 0x13602b805105320134221809303ce111a46fc4d509ad236e38c87048663018c1378535066123664228492815b010c06d80ad004d235e13480da91a3289415c8836919f324443e8c92918f288439a88c680131bc400448cb8b721222464c89f112a0f42463c92b0951231639283c68da7211436948c3936e28c2460c62d142d151638e8544917721f40bb47f58f961fd245ccc1d0e5d22864508008916f1c941cf46cf943e019c03885a70d9d188e50f87230b19186e30d862302f1032e6488c9a815f02bc065860c8f3b1e740bc4475891e11d245ac1f909ad22b62d0817891571ea454b87ac911709840b948898cba05e243bc73f113a14fc4e7879a89bf137c1864471944a11dc2478470909b11dc23d8a2e83bf222444581de8a4b222c44485248e5f21dc426872e8387222444581c283c3213443b81e08997222c26544d79112135a1dfc84d10ee0efa286c8890a190c6e444831a828721340a141f9909a21dc0fc435d909a21dc1ae43e1909a0f8237fc84d10ee1bfa37dc84d10ee1bea116c84d0459070642681c086fb21dc1be435990ee21341ac423d90ee08f2005c8770016318c63c42e591160b92186c88b061922a64448d78914f21dc63048a590ee317a3cfc8891af51e76399857d152e1ea21b3c4f10f3a1e7c137836687931cfc253428387920a0c16748a3944a11cc53784528eeb27443cd45f58646295c19543ab944216d448f8818848319fc2fa40ef841e03bc3ba41198232124202ac0a10641013e1d7804f075601541d74053943e289423b847300a60eca119c8771112213411984d70a5a090244bc4cf09a31344113488f8e4a208a446ca250fa61d9a296c52d1a89222e5108e8513a23a1a444cd6f111235bc3e78d709113287415e8d709103322c1f6454988fe28941db854915ae115a43ec68503ba286208fc111023d21de62a81a318ad21c651184290ab11b9e50c8c7d19121b9a416ca25105a11a242bc89f10ad198671d8d9f1c5636d4330486d8142284a431c70d1c5d09d613a836a8b1b287c48e846e89a705042c6415589a60f8a097c12f02aa1292430cc9103b6324a0f8c1dd18ca324c6378602814b286c10a80a503e1217e10a813f03fa02340fb41398272055c252485d83462adc3224859869e215e047832486530d3c047832890ab21345098bab0d6208b2429c835159a20ca428c3910821213e1638320843f087c426cb83013a2e1231bcc71190a1fea0d1c1a30c6e286a425c4f9113a1eba424c7831aa120e64a787ae906f11fc1b7831114de11ca417c339011e0c9a416ca89077920a6318863302e92096511836f0b91208e50e887b06d5208609f881f8852104240cc3071586127a408c34906660c92406c141027609c22d6ca190dee16b2405c03500661e4a018ca1101ce00c221aca1b0c6a10d23c7c227193632c2330c3191c31116622c845e845f04441d542278cc2089a0e1c66109ce322c0e18c9f0a0632d4284822f06361e0c2878d510a2e359c28e8d7b0f1e132a1f1c66107c51e9e330822e8a03198428046af8cc2070a119c661046507e633081f884831984120447d943a26741cf445995661162109c4fb008a1abc3d341eb9436084c0f540a38146010401340b588fa06ca018ca11006202d2264c5b90991104e21184128a1728944ce87cb08d50f5e21f836283bf34e46a983d70a0a35ec2858d8f0a1e368c28b8db90a3a1d2c0ef84ca851b28943e9828c901328944f487dd08bd19ce64f83ed080219ca1bac3751445200613b84a88d2f1a5c50b47f98b6a185c30846c7944610a409f840e8c8b286c3638a510c8919c63fc8ad31001048650c8121153e19c2403c201142d201627c86ef07891f066ac87c11ab51fee64e8c65099d175e2eb86f714251fe63fd87f908b5200e3b284f70f4520063fd87f907351ffe51084a115a612a233bc017002209c2292c6611c4a28841f98c9b1962089c69c8d4d1ac635e46c58d9f1b6a0c641228e2f0a4a133c26983e309aa135c26c82531c3638ac33b47f78dee16fc33d46779c820f7c0c682e50cee0c3420583d91c7638f41cb8e130a5d000e71b8e39125a000a3fac9990b951e66037807904350f2e3cc83ca8fe709bc1b28537050d1fc629d84488fdf288c214813f07191c1e4f487068e5b01cc39647ed8db61b8c22e47e1944a1f9c22f4661997e081c65e40918cc202443e88c348123024462647d1987e31045358c2c800738dc0018e388f8b0ae430347c388b62b4c1cd45898b12163c0bc47bf85fe0d823dec09b06391eae196833d066628ba059ca1102e6167405947618ec2174a3d0c1410d49022604481be8957287c2558abb090118de31b8a16831f156c2af81748317063c0c58a2e8f3720c456388328f23227c448832a8f1f363c71f8da31c5e36e43a5870c8f0f30741f78a151892312c0c88c2d07b90d7e50d809b03fa0ac650d835f05611be637c889713960022379c3ff1b69146e44f832486cb09bc0bc8735107507ce50d836514aa07ca27fc9a30361139e27f84e71922324c6448c7d14e231ea28cc87b0fa621d21aac3550a3508e61aa8518844f089c11c46618122313a28dc6f30a3509163798e1e847708ec33082451a851e1611d8d3e8f0708ec69e42559b9e0952103ca15040e28421bcc06706f1021e00f80868173284407380890171)))) (q (q (ReplayFast.packedGroup 6 0x21ec2e1806d14420d7c17a8581070226b42d5872509320bfc4a889390b2605d40bd84d7028a15cc1d585b506ea22bc15f813b101a19c4509825b08d212fc4458800838f28842b889ad10f61c9449e88910a4e071c1b4880f09e2250a391c08f0e8119c6377872286bf286c09f835e857f26b443d8725057e19c42d283808ce30e342e383910ce11ea644f85188d4b1e146a845d18e7e0fd21e4c1a7097d098627887a8835b0bfc50b81ad1432288431386e9105607cc31b83c883e728642d9867f0ba106b650b8a1114460bfc50a8a210d4a286c09f8907033207444d68725035a286451085bf0e4a09840f984988d4b12c450942bf871a171c1c884290ad60322130ca1b027e2884352808d037a0e1c15f8261139e1ffa0f9ca1b03fa04fc50c8a210b7e02340f9869f034607444e782db10361ffa0d6c75910f622440d689590bd321142f4495984f61854278866a92af1ba42ee84f30199193e2c9864e86272a7c189495589e2051235dc5790d7605d23cac3910f29254645888da92872884137881b103a250a300c31b114e18024a4c1750af216941cd493d8e7e224417a893c928b0fcc2a7493b8b2624ec0ba49438b6a1ffa49ec80302e924ee27b86e9019920ae5108a1902e2273c2df882b0ffd24e62b3856505e215e449bc71d0e091fce2d18488879328844e786e90b7e1fcc3ff865d0e76164a115ca2113820f2210ec22b043924ce51085bf104524c627d844083e3286c31386e90871032e0f880ca8c3302bc0bc45d186262a7c2e840ff81fe12da2c4cbc10b122efa30bc6170c3228c2225ca13015e112a369cabf0da524460e083dc9213354447fcd67114d23ce6cb84d88787023c1e1832281fb2f0407e8bbe8f8323ec45487c109aa1c3c0aa404f809e287a46bc07702e1208e51089cf0e7e1ffa0cbcc3f032e31023fdc56501d1126643d882307e32a6c24c4193832608c20f8cc7d14320fc40f887fa8f3f23fc61f461b987e186c62045018b4e1232044c013002a02220a7c011001e053a11dc50104751abe357823a8a07140428142e58d5e140a115c2e5045514363cf850c916f1e7c6c848a78f3e363a048c091114d1e9e65b87a6914b312c452485f922228923b8c87b113e221c1938a11011e1dc2188c7cb058e0c4241bc8b71439024e0498a1a8203040450e45458f921512410c1a110bd1fe641b8a248df3208451146718ce2287a18bc4290722108c18b82e887af0f5c511437980e20de231fc9550df1021e00e808687c724241f1459f8672167a1faca13113a13e44258805074209ea075c2b9105d03a643d86c0809f03a407585fb009e21341fa83ac8c6f286431f853d0dd20b6a073cc7d0dce18dc65a8cb10f4e23ca01fca1301ce00fa239c6e30ff1096e509834f011e28940d381a514de09c40b98473086608fc1db81450542096c0c388d6925f284c1a7808f034e06940b9823f0542096c02780da925b13b420445d38b7a1c2a274c4e90ba51cce137849281eb2f045df873301e924a615c8339064523ae26788ea8e17286429f870a9033288448f85b11031249e6dc8d971b45248e12d823e893b081c0fe849c924314f42f746ff8dfe0f8a48ac33b10b10fee1fd8e3686ef329c47041719432273c3748170823f0b1408f40099392002208fc27106ee047a489cc9b09a103be0778a128a9f153c31b44a39b2e367a1dfc26f0ae6128c0bc42e385c61fd2113c3bf044d08660d082150431244623f825911451e663db84f10f5d01460288798921f048c25446018a1e368c28b8db90e9638945108a1f1c220e5c30046fd8dfa2282486c37d07e50cc603883309213319437f48f9872609aa391c4f30c11029650d81a10149128e39a8723094512c650c89cf0a7e1bdc0b8c5bf096105be0b88a4302dd1e1e3c388a4897312e416748a99aca22a22a7c8bb193512ee19d8296889713b422541f186fa00140f8819488f70df425d8c4088572f045df88f901e90eb650f83b314ba0eb2102c3b708fe0e7a0d9c42b08f60cf410281b2809f287c07480eb009e09a229cc5390a9d0f364ce8a24824b047409283cc9177100463e44bb983a12ec50a4733800a16220edcc911926076c45d41319442247439984a6823f04c408f43f198fa326c3fd89090e1d07766488c930e1e07740ed83f09217091471749098cea0df2027c115009d025e50d8097038917062e088a8920f286c04d81c489770df439784bb187d241665a87a6846b38dc11a8e389207312445248ff86b6310247dcd63115123e60c3858891eb246c48c8a130dde13e420483a1039f073c2b948f38f06089c0ef48f1806a00cc3c643fb87f638e2475c4d103bd23a628a8db90a2e1d2c30048e786fa31c23a4c6ef0e91102e1be84ce861b102c18648e59a9a367c471cd631152362a45bc999116d0c1e2b98306830b30fc6208195030a186a470ccb1044d1d861be8c711909180628e870d0c02132a1fdc3f907f605da38fc26f0c2a05e413d8abf0e3e128a080c725133204022a8ce37046a38e2045c041011615421e1c13504e1047e0d2811e85070f0c1414027805a009a26bc4e90ec1111e4d589a51461110e047834f0d4a0ab61388320815b02b4138429986460c941388233854611020fcc17503cf14ec2a740938dde0d44558822880af07e411984d7055a34c2028ca9b0289) (ReplayFast.packedGroup 6 0x273c32e8121027a05e41ba88c7075d096e5128a231432230450a8a1b027e289450c8a21139e1d4450f8423142e096c132426184de18840fa425b944a18b4285413d893e04f42e7817884370dc420742018cae1c5a0f9cd3911c905c64ef86dd08b904965098ba908f502960748a15014a287c211836f0ab103a650a80a5143e0dbc21180e9143604fc20740e981d228540528a1f06de108c406840e81d3284450a80a5024a03a4333807100ce05c450f836f0846319450b82ff1c2608041c68591100a07ca100ca210e7e22443ac83eb183a072c0488c73185a30d44818c6f19160fb43938e471c4a0dbc0ef83ff0016139c50a8d450bda0bb44018a1317561ee441081c1194e0f74482837d04760fcc2a7850911c21e146a88d670a1a080473987f91b02229c27285111a6234e46a688fb1b1636946dc82390a3a132c71f8e2f0e1a09546da8d971b3d08063ac89e90c6a1fec26640e9814a04945108a1f06de285c0b881df05fe03a20f9ca13069e287c211836f036610ec217804f011e050449780db08ea0a843d5823f041e134c03a86d881d321ec3ac88910e7e1e640a288d113d227043ae87fb01d2159c13e41c3834618d42344171942e28640de8a21139e05c429b82ff0eb2224439f827b0f5e13c42ec418184f609820acc08f0965049650a80a5143e0dbc0928a1b0d3904965088a15014a287c1b78423024a20342074125824a0a941e84125944230740e58c2d186a029450f836f142e0bfc2f68bab03820f74452815903be28842f68a13011e285c0c08d9707d6351460e81cb0122285450f836f18ca31cc637800b144217b45098821194e023c39f83ff1c8e38946e08a171c26019c03882010b6a1c9c1e887c5076a227c6c08d3106d2070c27b8e73055e18d4182828501a604920c0c3d10bea1f1444f8887028a13c41b441598bda284c50c81bd02e218dc37486270a6e09ec0ac8959030219ac44f8771153613c4075821a83bf0edc4ce88a2837b2864374862703e506060f98a1906de0604417847f113e1a8c12d418184ae09ec0de4127942613e444e84ff0bae0f040c740a59446049c0528181144602940938443053106065088a1707120e1c50a843f05fe16740c081df050e284c09a83c3074e09c42cf81a700da12fa292c08b04e5110e21f82ff142e284450a8a2106be0a1c509808f0ab21f141c884230b1a15c2203c09f0f250a1e510873f113a079c15a84ef09ea15e436f8175103209bc1438535057f09ec1df429985fe077e4998a1881cf1d5c3ad8948814b049c51180e7057e2884203836f07120e1c1ba872505fe285450b89ad06f202945088a1506ea0e1c1c4836f080e288415f85ed087610bc1ff8c1d039602440058c6518e6139c50b89ad0e4a0de41cb8e471c2238946168c351b821674221892910220a645d48d971b02221c19e833b080607045cc814503b234c442083dd08f619d44528c7107e6322c1f6854f0a061e9c3c1852508c639cc0ef84d10b120d72292ca210bda0a941e840a594260294050852508862842292ca1705ea26b450887c504ae15842b8862f0ed6149c2e142bf85fe24cc50c40e79422049c51080e7057e14944228535113a0a1a292ca13069e03ac2c68a16857f28842f68a13011e1f142d540e794460afc09382ff0a4a039c15c82a507a1039e5118127057e039a1dac429076a103c0a082728bdb22742f645ab942e16364d6825689cb10a425d431789a222ec11340e79b020bfc6cb8e470a4a10ec2178a21072e38941ff8c1d039630b461a8dc10122002c50a8933054a31f41e8880d0b8e103c70883910852109c69880e7142a0e4417f8a2106be285c39f8725135a0bd40f3856b0c5e09ec42540e794262eac358808f1042110c0e088110866329c0c183dd03b20c5c45284fd03c231d417280e71ce626644578837142e1b7c2d4852709ca05d2292ca210a4a0ce415c85f50f2217b450945259442391c50a835f0a4a20342078391084615c450b45259b0224cc63e8a2107d635141ff8d97183a072c6168c351b8202440058a1507a2227c1b484f909e2284c5d586b1104217d40e08ca7110e0cec1ee8d31114a31d437384e70a0624142848783063635442878d67114e368c6dc874b06aa36041ff8a1718ca26b40a28c6f03c2201c29245718e4a26b417a856b04f615841df862f09e2079c29383691426101442b456184f619ac27883be89ff1bbc2ed8593031e1fc225dc03309751026269840e86cf09ec3ce42bf85fe2864499425b8bca256212bc52911b106f64ac866b0ee225520acca190dd21d5c31785930c7a16e4304812106cd049e511812702b2285c17f843f0e4a28844d6837506de0de40de41599446049c50a8a17135a28843ac887b0e4a17a40ac41bd8eb221ec448873f0bd2095a0c0c137033206f40c08440838f09ec0e3857c82b304dc20781590722108c2b5827a838f13bc14041ad9b6a09520aec93f123211ba0acc137081e21c43ca412794460bfc50a8a11035a285c1af81c7142e28545118a11035a0d7c17f825b06720ae43918a130dde158c51082f5135a21ec39285e9112a079c1c0895110ea164c0ba89e913ce278426b856109e619c446885730d420f14204826b12860efc0bc8159024e05743aa877d0f0216343568a3111fa195427f425b9446285c50a8a11035a)) (q (ReplayFast.packedGroup 6 0xdbc50f8347067220dc1ba8a21142e0bd429386e502e91f663d484c314291ea619189e90ae20b8a196c323065a27a43d4459982ea13cc2cc47d7913e0a9415a47d5812230740e5427584ea2872073c0e7143d0c5e18b8a16876b0ed450e47979292287a113c359044d1bee1a7889f0e7e0ad21acc6fb06b1028e11880a287830f04511418180ce060212dc25b144513fe27f8a1287971e5c1e547ab8eb20c82181c891060515c645885708e1722c438540cf819e284a1d6c3ad14451d8e3e6892082bb057450f456b8ad6287a12bc257143905c60b88a1a8b1b163450e421b8436288a004c94d00111b963e488da809b0bfc0264315944a0c542344455944a119c5678454845308a450d431f863e2892160c2c10ec512de2ed86e48627286418984b6893f127c50e41c78fae071a0f3c7cd03cd03060608daa8ee71dcc512401d804200740ca4499893228723cec7ed14351e6e511836114ce1212229c1a3076e25bc22945a38b4612aa3ccca1f115e266c2d44795915e1dca13bc1a304ee25dc2344793917228520c5c18b144917164e0883a87530dbc2e24303913e22741d48326818336b418180c087730d3419543b3942613cc2af83b885bf04dc50a42dd85ba0b7c1d9479183a206623c6c42504911e0650e833900d20bba114c2291562082a3bec9cf0a6e1e6a3baca151446134c396432986720ca23b8c6350ecf266c235476380d20f223aec89113821cfc3ee865e8eab04dc208472d8722103a395c3b71336228a38bc13f0bbe286a385c71b0e091c0e4a7884a8ddb22bc50f46eb9442253c3ff46e58c8e09b236cc73f138209bc41d46d78c6a1c0a262c5670aca09f40ba829b098901ae03580b68ccb1f7433246d1943e108c11746ad866a05e2117c22f143d1a8e03480b68b97266c2e5464f8c6a05d42a685a50c9d172e3ee85ca865f286c2c9832e8d2b1b8c37881f484eb07d413a43c1887e0f0228cc7590a311a164f488a2810f21f404346298c52232a335cc6f0dce322c33946579442253c499463d87a228421e0c3c11429009644f8895064d008e01180250641153e13480b686b3087c2718c35120631c41ac854f142d0f7e71f83df0b0118e619c8722889b18cc22646218bbe0d82301c6e505b103e607880f90925107620e84108bb318bc2a2431786ba0c5a2e9cc7d0dfd173e44e8535107905be0b78a148b570dd41b7846a814705cc051459b94262eac35883e0853334c414c458189c2137c10e4577943a1f542c0433f867e28422b8c7390aed06560ca8a148ac3068c31a81c48a9728944e088088a67068c0f5854b1431143639f877489d70ae43f044e58ec60bc2086c10d0c71132e18d850e889f0cec1388722859b113c16644bf8f4205ca259c59d0645127e3e389a11086223a1abc49506ae073223fc8b1126d11ee50c872b0e150a36512863513d20a3223aca250c6a110e4ce818a8827289431a876687e31f1c2f443ed8c6a1fd21e0c13708250ed60a2826f07e107e613381f88463052c11843af9c8e0f7a0e7c9191236073a1d6c137103d0d4e4d68948869731bc30188e083a710a40e940cf8dd6033a150ca1301ca1cb212dc43f0dae08c41b04055869e0152118c14702e508861b78484842331946378945142d071e45e86de8317115c56b8454809f013c51140e99432273c2e940538f062422027c34b014a03a41508a15009e108c1c884291422285c50f8a210e4a26b42b582c7087e0bfc3e383d1113e014c2fa888706722b1c3e487cd0e7e0f1c4a480e70b3613ac1104053858e0f4444f8a1f0e4a26b42b58a190c4e284c3758533038e1f34073404f876a284417f83af01d20d2c1b783531432285c1508627014a0b1c510843d0862285402981b3075a21dc4e78a13011e013c12d818b145e084410182310d0a0f6a1daca1f05fe0ebe4998a18875b0d2c3e380a486a70d2c3e580a48697288c51287cb054228645128641142e03a451089c3133a29a450a846b0d2a0dd450f8423081d0b8651289e911190b6e5088b9910a90a8650a80e91442284450c813310ee284a09ecd670a1903de0aa8401142d03a60748a1901ee189c50b41218e4a1e3207bca1501d2288c50d813f0346241c50840e985c2286409e86e91442254c07481210fb203da090c2a1024228840748a25058e16b450985f506762842090c13d144218dc6988a1514460d2c50f8e13143228844a9813d0dd20b8432e8e47054237042df8e25183a072c6168c3518f6024400580f7144a39cc1b78a1718ca100463984fd1912327c2818d9707fe16b44e7812105b614dc5098bab02f20d140e088c707ba0eb4452847f18de360438a8a110f4e1ac43c181e111d503de50c8a21019a03dc27b827c8697288450c895301d204f43748a19144216fc4e782db104e1ffa170c13d01d217742ed826685570dbc2e342a18f8e03a209eca2302790a666a283eb11bd04f614c8a1b0dda28844a98a190b7e28544118a1f08460dbc20740f7943228844e185bf05c21b4432e80f702790a6607487cb14490a1e19d85f484b70ccc1a5832682b331bc38a40e9943228545108a23139e16fc07482ff144a096c3748641055618dc1ed870b0ea201dc07b8a13143e108c14c865d019a0484143817909f60454002873504c605645084299944217742c9827d06a50a1e50c8a210b7e) (q (ReplayFast.packedGroup 6 0x288c21f8360808b285c60e8a150f0e0f74065835b06f9010610f83dc8073003c00b83768057190c15640299442010401c845108c20dd460e8a15008a00a45d481c10f0e0844508802b142e288c1b78141014e2ea40e08c1d0bda10fc61683dd17320492053c4110bda02a41a583dd185a1d1c0538bbf17321cba1a5cb99024902a650f8c1d07221c943c884448143287c390891d088900a602080a9002200a405040a980820d2c0548a15144605042208a1086970114020801108c200a41a58041005201142308011183a28542f6821f00aa28443218c2d07ba120a1a5c2110f0e07045d480550bd901160228a1f06de288a022ca23183a2eac0e08787042228540228c2d07ba0df450b835b0cae032e50c8c7d03423194653834a8147032c4704045942a284450980410056004400680290145010602081c11756068c51183871442154c2d640418f0e0ddc1c38a228073068c01c8a21008a087c3d48ca700822382022c55306ee1e1c0e085ad175501063c38a15144230743db8c7d142e31946378c8501960f7461687bb008201142f68a128f77155c50847b794460dbc50f86568f53288c1b78a1f0342195c50c466f943632a433788e086ef06a41bb855302b11e465d48a13123e24742c48b9907f91c5648287a70cde329a241cb99024911162418a1e835706ac0d3871506ed084650b8c650422238422281a1194d1dce457854a8ecb27043e589908eab1f0c50f42cb913a0b2c0fc474d943a1f1c1b546259912327a30fcc3f1882187c3128a3089a334c43c184d087070e0c51144d19c2235141f58d510a1213421eac9c307a90e0e21f83ac839f284c2b981cf1259072604d8a10827313bc1c1412f94421cd409c812f039116a651082ff087e12a439a859311110e3605f87ac80df01e403785a907220e3229bc179048214dc33d45b18b6a19c2263c5b10fe5073621d81cc892b05d41c084c6839b12540e6448388de2a94241470f874e18061ba854b14410c5e63283168b9b173450944d19ace180220ac86101e9090e17f841482a309f40a842278486248a0cac3fd18ca133c10f87870422285c2688227119e1c3c002819482331d34511410f821e04623a9c2ff0f35186640286188403284c3778563040115561a389c10aaa28921adcc41187e324464988cf0d360d6a3a2c54b1441040e6a688fb0206356a1efce2f0a3e0f7a382ca13113a033a375ca2302920f5a354c347138220b2110ca2308420882350c7cb02a6287224dc89d0e7e197c418827b0a7618bc38142ef8a52126a054c4fb00861c02053c0a9014e0bba34fca21139e1cfc25446838fba0542337c1a102b3285c6328158836326b4341885b126a06c231fc46f07221d5450a45cf829a08da2e4c5e504f516561c8838c898f1c4438544c384fa152a222ca1918f6100444b43838f6e0a02185c38904e1048643d812083a7074c50a41c58c5e19ba0a8c9c10ee62acc22f410391f61f043dd8d5881ff23cc6db40bd86ea22bc2e48a1e80b3016450d876511221f7451180ff13c62774439894f020605445118059038a2864185889100b203fc439815114461d9427b80bc861713dc2ca8a150f222842081ca1309ea1d4c08141c59436288c10a8a15033228420a8c94f00b2286c5118151038a253c04188910eca1cfc3d787b10f6e1d740bc41c58e7e27042da8a150d721ffc1ba85c7143d040e39f87af0f621edc3da87b31382284c08181c506c60e0c50f891f0b6a245a081c1790b9e14d40818444838b1e8c21f85b5098e0c2c18240bd817a284450a835f033204cc50c81d1142614fc35040ff80b21f7444880ff14461d9402e805b10ea1aa40408a111426253c44887dd10ea027450d873f0f4607141ba88af143e172450a41c593821f740e281a3098628520e2c45f1322146450e899d142d03fe51187650e7e2244375877900b2286c508809b10ce21fc43289c1083228540a8835f0d3e07143ae8a1903a2068c2df863f01fd1bae27b88388d8713dc1b440598ace016420c89e90fba159c36187650e7e22443bc807d129e1eba02cc05d00b2164a369c635142d150e29b8845138a1f2c3698744805f004400784fb09f221b401744ab9342246c2554519857218e2232c4f9129e0a2a216c8990a3101ae508826900d605da1fec72f14290d1e4e88a20865b2874031807104de1f2c24b406980f201c435885891425008e03487cb07120e1c2ce836f143e26645108463065a1f2c3ac8022865b1f142598321080a227c0e3828513821cfc06981750b761baa034c36f143e118c0bd83a700d20cb41e4865714310cb6509846308ca0e241c3859d02f60e9c034848b00ee288444e828480d305ec1d387cb07120e1c2ce836f143e2664231806d00d210142a1832285c709ec140402387120e1c2ce836f143e1c94510846508c60dd450a84c300460b8c216889f08c611941c483870b3a1f641b78a1f14422854261832d068e0ce441b806d091601dc14242e38e0a0b8a011c46308ca0e241c3859d0fb20dbc50f8a2106ea2854261832d068e0ce441b806d0916266401189e90e0e159c50c83fd10e9008e011889f08c611941c483870b3a122c03b828514410cb6191832d0ace1ea23ecc389070e16741b78a1f14421194231817302f61f2c3ec8389070e05cc0bd846507120e1c2ce8a150986) (ReplayFast.packedGroup 6 0x28841ea8a1e850b06e4192426398f6286400584fd09ce10046338c7284b71cfc2e241e58bb6079212cc5db06a10796377846481d30d7407441a985fe0aba082c0d90521015602a8a1081b3044c11540d58b761ae2042c5df0b8e2852024c049076101fe19d832480ab03540428a23142a041402a889f04b2288c03f8a1506de108c20740858fce1f743f187cb05a2063c50e8081129e284c37d882e80ab01fc5118a15084603541b7873f00aa270441880d90352021420781750002134a0d4c9c1144601fc50a810501aa01541b781e506de171c0d4879a83cb1cfc41880d9129e108c3d1808102ea079212cc80d07a1079600084d3081d041603f8a2301aa0dbc02a89c113d2158c2b2856711220bc427284c5142609f400081050c6a285a082c4cd0846134c12182510e7e0edc46e822f091212fc07cc5b501ef0e3431d40d5917e253c2dd81e480ff288c4e0809d143e22bc07c896912fe27a4362807f098e1f1450e802301aa04144578391082e03da082c623143a1cfc278872501e1035651180f913d201fc04e87c5143a008c35b86c501aa0e442ac84170515035607c89e900fe02743e28a1d143e22bc1598105129e079203fc73f138203e44be80d51062036432f85c504b227a435b86c513ca277c4b48a1f115e015404e87c5143a188c03f833b0646022433b894f04c6151438e85d508de1b3448c825b079621c450a425b89e21e9412d88f880ff287c09687250c5e05d42ea807f0be1098e0c781751426021404082110f45035612c80f913d225f44b48a1f013a227c44e8a1301d62874192833f067604b4392840501aa0ba212cc0f913d2288c02a8259113e227450980eb143a0f4401186770ee90966511839101f227a44be873f00aa270404e883101b21f1450e80230e5a121450a81a909a600043618174835320342fc40f18f9605e4137832d01e220d207cca1f013a03e43ee86a081f322bc4e086d7142d03de2dd84b711a6161a074c0f70ba50226231832280ab01540bf862f01d206a416283d1113e022450e80f9142615bc14240f981d206a416283d1113e022450e87cb13821cfc131865f142e12dc27888ac81d306a416283d1011228745118023078206a404e8089143a0b141e8889f1446008c191833f04b228743e5864701d2069c14280770916285c036899d02fa03e21e0ca130df60bfc3cd8a1484b301540bf862e81f31e6c50a405581f2157c509808103520b1400a801307a2015444f836881f3022450e87cb02fe11fc0d482c501f2227c31e40f984b21adc362896902fe09f40d482c5011228743e586e502ea0a1407c8a170942288c1b785fd0782284c2b7845d1429128625b85a1050111fe50f847f02ea0bd450b445d8ea60a2a12cc17f04fa022450e87cb13821c2450b41a982fe159c13e8089143a1f2c4f489c10e12285a044c4a111221cfc250817f0ace09f43ee856314260b0450c8707076e19044f4800d0026096400a89c11062171403b87fd011206a450b845d02fe1994128878088bb28642de86e908ba0f6a250c09d1251122612184a088bb176c244865108b9163e26d86f281c3253c49d403d807a03821c2c2cf070a1eb22bfca2306de1b1a2bec559090a164417f865c8a0f26b4462437b8f920dea216c56313d210b221cc45d154610e2206c423026e1032282c1550dfe1056403841481ff360c26d80fe89ab287c4cd88af0f3205e455d8378896b28442ce86a28907284c27986ef0b9904b64588545025a1b7a23dca17135a044408b801700261c943ba8754871b0e343d144518eb22562222c7e7144910ae47d88a90a5a135220eca130d1216dc0bc43df8a4e05f21eec9c10ee10a0613d8281129e13c42be439f923e168a1beca1f13320572170c4250b8d0a36512828d15ae0b821bbc27d14490d2e50f85a50afd0c561a389c10629082e04e81c904150bde03d869685e71c341ef428f8dde279c4e4828e855310bc20e428f929a22820beca1d014a09441cf416d942a04dc0198429075a05f40b64265826e09942118a1f115e2882108c33b10b1078609f82b0837719ac48241b7867e0c8a0d5c4fb05520ad20abc793099d049650b86330969038e39f894f1005032e39f82f6815322bc36b40a7867212ca022c5050a0e14b46a840398cc6284a014ca170052288a015c5b908f500a60158ba903821e1c1088c1d007200ac5d481c10f0e08445098a11183a01140158ba903821e1c50a8211142200a460e80a9142614fc33786ef03462f045df858f014e008400280f5048216cc33d89cf1441029e09b8a130856032c09b80a6819713e4179889d0e620ad2054cb9907f9011650c80cb100e218407a8b9907f900e661683dd17320492015c02b175607043c382110072284435881e0807300ac5d581c10f0e084460e8a1503220b6c1be402b942a284410f8787007202a40ab808f069e00ac10f8787142202a450b81570422288460e8c2d008a0f741be801d0cce19d42df834f011e19bc3778039034616b44e781b7037614dc002826901c6010c13885fc82af02a450b821f0f0e319463781ab042219bc3778039142228840148c1d142a068c51184bf000222540ab8a23087e1e6a0abcc2d008a0f742df89cf0a7e0df43fb86670cea1a04120828f0e6a1f7c42981570b521e6a156c73f0e0502a62f68a20814f))))) (q (q (q (ReplayFast.packedGroup 6 0x15e43cb85a5073e0d2c0ae894105d209bc2b985290a6a0f1c3b587771156252c2c282ef079d03c65098bab05b6365c4738881120a08ec15f8a110d622e6410f8d8114421cfc1ff83eb1b821c944d6807100f2163407887cf1ce60a1c698822c857f0f2c1ba8379057d0f2e1ff8a210ae60f2c73988af129e08aa177c69105dd0ea6508808f0f890b06510843f09ca28541d482c1142a13944948095074e0b0a160c2c30e4a26b41ba838707120c2c1bc863f096609bc2b988870a520f520f1c01510f626b43e382c1144200544d6872510f61f1c2f48573072215a404182b90ff20d2c50a84d503c6284a160c145142a28844d68725026e0d04061c1370ad60de41ba872c8107286432b4015942a13ec50885570106287415c8a210e7e13e4509882f002a253c18a85ff0ffd0056508808f06720e241d38015018606fa0f1ca1105820ae431c8a210ac218cc4a7893c8107078c041807d010210620f1c4f91426151c50e8a11058228840f18829142a1586510873f142213ec2ab870f062a253c2ff87fe8a8f195c50c45458a4e1f342494335935a1c942ea887b0f8e0cd42f4857a8a0f28944e0850a89c70e9c2ab434b943e22cc1a544d1944a22bc16883dc8857243423743e78856362a1e5ce47058621c42684319986a131207dca19139e03ea116ce2514420e5c6cb835d07fa117427382e50a120c6c28785170a3a08b41f78881120a212447f8da31b721d2c3868e2f1c7e16041f38e3b1c56386418c8db51b3e362c47d8d4d1a72195c17940d994420f2c4a78a2104fa03640d441098212243a0f1c7db03c511ee31a8a2485e731f4179410b88f6042a1c8c63513d2172a0b0c161118500f6509808f00790d4e1c8842306a604b450f44b591f612d21a9ca1f0e4a0d4a26dc59d125112b635284ac87b334e41ec44d589ea07e2179c8e705e51326473890c87b312ac2644373944612cc1b985588683288c1b78698861b0c3472383d884d3019c038807b09a901ce0e48ca6807b284c03980e50681006600d8019142609a4047803c89771d5c271430786de0c1c50f4435886a286a256c8ff0d7e12ea179cc8508dd09563e3814481ff136c07f8dbb04aa08e4179448986ea1d12049ca1b0ac6024a1f2ca230026003c09d82e08587288c21f879a825734e4244404789f6011a075c0eb144104a619f832481e3270407840f99a760f92075c05d00c212b42838a11025604a439c88bd129e060407c82c3113e03aa256c2d10e7222f43ab84ac81f3253c4e082f7112203e2075c05f01d6071450e42c3929e171417582f7045616d41614507942622744a78a1309f21ce415a40ff8b1e03fa272c6431429116622c840b0e521e7a271c71b0a8d056638b8a148073284c27c81590071133e04a8236899b307410f44c3985a130a264c8ff097614b46a644c794260d3c01f41678bb6132206bc0d701a6059a10fc21f120622943e8804088df319450b878f08de100463e840a868f0d1c2534497923e15cc1378529092d10d602a8434898b240c35e81c0892f28744d68496808f011c30442619086185c13044518bba19c21f4c45d0dcd0c2650d85dd012505a6448845082cf286437483e882cb253c39f87ae82c717640ba40a993ca059c0b2816302d20c2405441c18382240c45287d11221130e1ae8c35114a3074488423d983a0fba01dc23d007506661fe845d09ce1b9c0cc40f181e2287225dcd69114d12d66b488b6808b1e1402244ab8f0a354a250c783008912263c18d5288ff32743d3446f993a2382236c7d518e511963ea8c7480171f540054091812231ca22ec09118e90ff6048800a87e70ff41f9445987fa133a1f7c3fd18e1087e10f83ee86b3087c27141c183820fba046c08d0b9d0c5e1ac8316820b0dd40824015802a12d20a8c15114490b861708a22886f130c51241c580c20712206c18f0b310abe1d382ae84b3096450d40d5917e03521eac50714390f2e2068a22873f22cc1cf42a98552288a155c2ab14450f063ca8a2487631dcc512438f935211b219dc7dd0d410bde35c8a2085d312ac50f42638ee228920c0c0630301086622c8a2483570bfc0d5421585fe1f5a0f1c7570ae10786315876282db019c17b415987421862044c75f0fb61c2a026c7590d8100be0178ca7183a072c048800b18ca31cc27386af120a19ac10f8786805f00bc5d481c109c602440268a1918f6098c3c382e9047605643d3403b89ce00ea026c1c9142a288c02681e103fa04fc51082b10ac227a4044857f0b96287a044c9e90d0501360f0802f142a078c5118a1503fa026c19d813f085201fc0b586a101121b1c0b686f9143e01341c784ba83c70d7c51141e186ea1b1c50a41bb83fa07820ccc9050d5d02263638a2101120f7201dc1bb0d5d00be60e81cb012200bc654803b042a00bc50a8199144500ee13186af120a0cb46328c72805f00bc60e81cb0122098c6328c73065a08ec3d38159043e1e1a017ca15011a288c09f81e313d201fc44f834f00762884017836883c7285441081e30f9611d451041e3942a208431a808d143a1b1c51083750c02270427581e282db28540fe816c807707f404d833b007604fc511403b886e08643368a2513d20c8c01d86c686bb0704271432d943231ec200862485d331d464486728287284c5d586b102850abe5128375084a) (ReplayFast.packedGroup 6 0x1cdc02f411f823e362a081cd4502050416510873f13820dd4082822b03d20e62169c4f106d207a214fc4650dcd08c60ec821c83d7284c5d586b101a9067650d819d03d507ee06a878e83df1f1c1da414b802a288c0f7814b096228820f7ca1b034219120a5c015142607bc50a41379b5636b417d830103f504d6509808f098d005609a8015143e04dc51180e706de11ea09bc015143e285451184230ab104d600a8a1f1446288409a8a15084604dc31a89c10f9626742d58558826f288c50a8137002a287c5128340828f16742454135802a287c09a8a23143a051c15b82bb04620f5a0a3c135143a005450f8a2306720f5c191832b0296051c04a859d053e1e3209aca210bda04d2132c89d0d160bf209aca2114460b4c5128635138204d42858265142904d65098a23002a287c50e8a15084604d416b82bb084a156216bca1d1426023c30342d3802a287c50a8a23026e0d02117c2d705a608ba161c5211c490b066a283eb0a110afe39b869284c714bc71e4245848a147a130c70d0a3d090e6d28dba845b368c289400b801613f2111c3fd09cd087e00584e683db39c429541e39ce213820ecce7109bd074e739852a838b39cc26f41bf85b628720dbc375060d064624b8a1c82db20fc13040138026133a012c0251435054e2a28a1c81cf0dbc244405f80be071206ec4391435035604683f2819f035451040a1895a02fa046c21f07dd022e0fe808c80cb0aec0324073913a143200ac0151445006618d8510802b00540458153002a01cc1ba80190e4a26b421f82df10a20e6c2d280dd09ca284c0f38387071209c42ce8a2101420e0c50a40a181420e0419a40a1925206dc16d80e70285022e51286350ea22882039c36f144a288431a87508033005400c8a250c6a1d4451040258db6180a00cce1101ba284c6a2801507fe26b40a9837517520afc1c383890b3a2884045873f142a064409b84870e4a329c1bc801902a60dd45108015135a1c941bc808b01ba284c3e38331048500666e087c51b020fac011810b183a05b473982ff17320eb400c8d310b1208b200ac15306ea037450982bf143a360c19c8a210446074c21f807303a6287419c815301ba284c15f8015070e0e2415c84db0b3a009450a8643074e154c0df8077077501ce51280c313820e443f3833b04c607b41dc83d100e6365c712808b142a04dc15483ad0822214421381d9183a0b8c698889f019e31f45d4835d07fa13f417283e9120a128418d8a13014228944cd86cf0b120e446e0863508aa030c7238e711c220e5c16085a509a2078c642878f07b2368c4748dad10260eca160c9df13ca23d424042239442287419c8153057e0dbc1c5837111a2030c1c887e706e5074e06e8a210bda284a0a9c0dd1426285451082c30e7e253c045810b913a0ad206ec15301ba289431a87511441037615f808f0446054c50a810b026a0c2c04583a700ea0f24510836f06ea04dc06e8369087e0d3c0e982c10bfa214419a410b857e288450a8015026a04dc0a9808f0e7e042c37082710df60f443d5889105861e8a06ec89f113a0c0c055c0ab01b9054e0478a1d1442022c1748a2501860e440a942e986720ae431c830306d10b8e60e821e85b72114294858d07aa1f3c0db42c18f560c2c16141d389ca074c1c4844e837302740dc42bf9432195a07dca19139e03ec2e44263944a02742ad855f02a61534131424391221d64171410b834a042a0f1c1c117320fba0eec00b09ce319423640539a6235141f58052835f2e642cd41a793c206ba0b6cc1d043d050e50f8725135a214400c856b0d5903fe6488c9301fe1a6c1b340bf9a8a1a9405f40fd990a0fbc07e88e6823f34ec6a685c082070fac45a40ff992605b464840f1943a09bc2a2408b802a289407887e30fca022a078c0151442030e51288af07b902fe1f588fe811717fc27b864e802b13e400a401986c221441b183750141005651180151422284c00c808b087e17f416f846106c1022e50a8a111426006404781e3144600543e28a1d034a149439284fb0342329c0d3813707860d04271872d067e027c0784019802a28440f181a71426068c00c8a1514461e8438782c2803328546a2801503c606840618bab173228441ac8143098a1174632866b0e2a329c01d81a71426391c51184fb032204dc0458d310eb20fac2508849027a02fc6c188ff1122288471283970e7e0e44739865718fa0bcc2058d390206362c6d285150682138c3708e11071a03fc00c811e8187307416d40bf9422284c00a81e3034e022c3ac8a23026e13ec4d68a2110f61c9405f87c70bd20d0427185730dc2030c38f408b9446022c0ee41e38cae286205fc0bf080d07761d38870835f21fc1c7415d8a62148c226409f817e027c3c5411f82aa0a6200ccc9103ba06bc00c40fd803a03d206cc3d90c95020e07e83e0802b288c2788a151442284400a808303c60b0439f84fb090e155c653811f1422078c09b8a21002a020c39f82b906720c0c1d48a1309ea079c0ae83530af20dbc468839d06221aa412180d907320d1a0aec2b914220ce4181812d0e7e26b426a8183073e0d2c13785730a6a05741c380a682bb0c54419411f81e2047c354894f0bfe1ffa078cd81032235146e08725135a28841ac83fd1c22307410f845d09ce03c4096873f0e4a26b427a81e709aa)) (q (ReplayFast.packedGroup 6 0x288450a813f0552209450f80b5005a06844108a13143a1c9404b81bf1b822e641ff8d97183a360469883971c2238945d484c3053e07f40fb81d118fa1efc39680f5143e26b4509863500aa02f43b289c10f3201bc3648013153a112a089ca23013605340198a1902ba01945108a15027e0aa44128a1f016a00b40d08821142628743928097037e20446e08b9907fe365c60e8d811a620e5c7088e251752130c14f81fd03ee085c1048c7d06460c8419e889f145e123c089802301e9044e50f89ad0f7e11a40e180bd0eca27040378012812f28740f38a1f135a0bd404485630f8e21ec08980970702164c0a184e905fe16c40a240b5834207f404d813f03ee085c10482b912521aac1c8834902ae02d2019ca2102ba28540328825143e0bd45118a1903fa026c09f882114261b1c1ba8033143a079c4d6872502d6045c1cd87890ede1b942064033904a287c5098033125105365108a2300ca286450a88210bda284a045c94f0e7e03c440b84f1056901960ae8a250c6a01945108a15017a022c2838a1c8117288c51280bd027e18d404d833b0186152c50f831d001a0b84119836280cb28940328a1d02ba18d451087510a0e287c1ba8a150d3901960ae8a191446026c510873f0bda284c032808b143e28540fe813f0846053410d817303d20d8c0d5844081ef1cfc4e0894f0d860b4407b408b944a0e441a9817b011628520aeca191446026c0dd8a1482af07fc512414f8cce01420a4c53f138a1932019c1c9144607f401987ef02ae22540bd814f09f605241dd415784ba0e9a0a4c53b092901a63c782e300d21e3a06acc7d0292286461683310a0901a61d1806901a904ce0998a1c821707bc50e40fd985a052418a40f5898631942f98c2d075a140c0a4847f0216244c20a8194811b03f4051401d847a023400e866701e901a6034879e82972eac60e8336829330b4488815700d2116207ec0fd0cce1d8204bc0890f2e12542ca818305ea0e1c04b413980f601c403386f7048104de388815d092904ce43d8254822726b443d872507e1014633a80510c35042e250834681ff0fac471402d944600b450c801506be2852048c73f021613d4132402d805a287400a8a2110ee284c0998a14805b28841e38a13144605240a58a25002a0f04016809b033a14cc30387bd046e0af444f817b13820bac39f853b04fa11ac4cd8a1f06c60bfc0d4822b02260e642778214805b0f0400a809101fe288c322819f06860524127842106c60ee417f802d029e1d6414b87b9042503fe13f8a1e81230f04048827f143d02461e38ba906ba0f3c16d8015195234c41728c7d0782284c5118149029628943758d4511321d641f581390a12090c04d835f056214cc60d8c650796070404883631b061b9c2f982ff087a10c448280ff026e2124029878f06e21a340f142439a621bac6a283c717520d741e782db002a32a417283eb0a12284c44c87590272288c63e83c10292052c512885d18ca024404d835f0562306c1b181c105fe10f421886e70be603fc09b89050f1e212434684b506e2078e5118149078200541b1843d01360ac421881371c4a0fac1e38a130296289413f80591c260f546c188e3048608e46cb875d1b3e0d140f143d5944a2704285855d04f90f3e0a58a2513860f1c50987dd0a7e032a1e0c3c70962284a07ecba9038203f4509427f829628944cd87dd144609fc42e83c083c706b40f1427f84fe28921e5ca250fa6110a1e3c015026628521dcc3b9144509fe4cd827e877310943a7434789960f641a341e390c609840f1438f9a8a1a941c742318e96238c1e3422d845a367c32585170dea06b41dc41e38706078c11843b9877238921e3cd9f0dea0d541dcc90b0a4207b410e81d907060e2c1dc8678868f192c1a343c38e960ef6431838287731cf4709421f8752087a1d7c46d043d0eb6232821e875313342324319863211921d1c4c908dd0026449800885b7319416d439f9426227401c439d83ca07e2071c89101c50e3e1f5813c85f7270406782fa81f303e41f3411f9a8a047a02bc05709b10e36137861d02d9090612081790b6619ea1a3c74b06aa14740e9821d10c60e0c0e240138d960d1a006c00d00250c66261835d06310636720818c871739041d741e39c7e078a1c1ce3f075d0de670d8e2a86e734ec25541d39c8e074a0f6ce4703d90c6e72384dc845b0c6c116413d827a143a1b8c13d0a2102360468880847b239c440410393d20c8202bc057020507ee11e81fa860f189c18342e985d2289211ec4cd04790b0611d82c086cf00ec16042e785ce02920cdc7c7109d065e61f8c41032e066a1adca250c5a1d9a0afc15f059d0d662d084b684ff2894457827e868f284c37786c908390c5e512834708bd0b6634e859105b106560ca8675062d0d4e17a84d0869728944e088af13321f2c18f434795aa115a0a8c15114410cde0468c84866b09ec15642d785ae288a140c86f10d20a02198c35b02a90c560aa835b07c507ee215835b183a07ea188c94f1c721c9c4768180860f273c2df86e90a6d02d651783a3016907fe23c848f077902d619b81ff0169090e25182428603279437e42fd85fe0eaa15fc89d0fc60afa17dc2d109350bbe3ac832085d30dbc45142e38e52035216fc9e9069e0c7216dc09104450b5e26985c6808f0744023405f8f92) (q (ReplayFast.packedGroup 6 0x129c026806f03221bec01e8180809b023c3e2403d8c5e1e6c21983de806b001c0478a1d0f89001e5118013143600540038a210962284c50c86e90c4e16fc1898637006a285428c803d0bbe177415580a0807b28743e3887b0cfa16fc50d8009142a1ba431380dd0dba194c2e18a1f06de00f201ac0131436001c50c86e90c4e1d644488a2101f61cfc176400794460134003813f1429001e0098a1b002a001c50980350c6a18c4319838100ea158c02688d114420dbc3e380850dde0ba4229807d03461aa444a887b00021c64144820500ee285403683e5028e0b5a03ec82909d213cc0998a150ea60f1203ac04d0026286c01a863511a22872026c007142622540098a1b143e00d431886330ac6005451084950bba120c1d984f301e6253c4028144806b004c50d8015000e013401a8a130126286c3778563142a108c1b7887b0f8e0d043cd85910166165c51082ff014a037405789e113ce094436d810b0b6a00f201ac075009a287c39280131436069c00a800714261bbc50a81e70f8e288414782f5011201f4197859309e6037413586db02da126401a80d30f3501d650f8013143601d2026c013000e284c50e804d01262342059c5c702820522049c36f14361bbc04284bc809b004c50d8a1f002a001c026403587120e1c50988950026286c50a886f0b3a00d40bf853b074e134c49883ba806b0ce40098a1b0dde164c0ba840d01ba05ec01a8207016501d64f485cb1441013650d8a130dde158c3ac82010a7628844a7807d0e7e17741fa40078026286c50a811b143e0dbc21180070b2100f650e87c70ea61e6c30881210149001e0098a1b002a00f450a804d0236287c510813700120dbc50e87c710f6023c1a781b3027e0f943a9879b0e8202e40ef842f066601d44f0886f0d0a11dc42685fb000e080c0be80a500da094405d849911e2202c0ad81f480eb004c50d8015007a2854026811b143e288409b80b906de08a404985650ace01544518477109a17ec10780db00ea13ec25f828b0bc104de39f87591122253c3d68a1b143a1c04278800906de04fc0ef81330b6a11cc0eb81230952286c4db8277059e1b7406e412184a205b424c411b8026286c0268577023617742ed84951441046e0268a1d0f8e1c9424c883f0b1a15dc24f80131436069c43d803d002a288400482f5011201f41c082f109d2042c2b985b50c2e184428089470d1e28c2069c2e7014a0b5445140b9844a0732026ca150026286c04785190eb2224406985df0bba176c51080090e020b4c39f80b90bd6178c176804d13d227844688283143e04dc0908280809b286c05c80090e221d64026887f0ef61de43bb82830236286c31a85cb143e0d0208dc8d1143e04dc090860481a7146444887590572023c01e801314360054510800901c60b4c4a7873f05da1ec43da80b9045227a44f0886b11a20a0c50f82f5026e022424a86150ae620a42da84730a0206dc1c2872b136e034c08d41218ae61402069c0d3106102e602a856511a2028650f807d85ea125201ec07d143e285401e801314361bbc0e880a101722852050c36f02860d3c0478135036604fc3cd82a10e461a14217833300ea11dc42682d70bf6080c11380a102ed02e603e8a1f06de053450e81d1007a050c510801314362ab4377834f011e04d40d9813f0f360d04150872303be10bc199807509a6089c0bb8187026602e450e87c710f6286c31a80551382264426b83df04f902e64518477109a17ec10180a183aa064a043c0a10a5a23fa03ec14d143a1f1c43d8a210026286c00a86f10dc62ab417a8089034e127c2bb8725135a170c178849507021d3413a806d142a13a4423816d04de251c48c893f11e2061c2da85a7091a116c307808700fa048411083e5014a0a541258247017205da0a6c519007905261f2885e828b1d64448827b02c9050e21d8356807b2e640098a1b002a1b8c510894f0e7e1c042fb875911220bb43d987b50286287c0e886ef09f6052450e803d0f8e1bc42238257000630b437481dd194e2eac261829f120a0b046c08d9707fe132c0a28e131c4a179c6208c7d0d62166c17980bf0c9608e428e81d3043a07141c18863035a367c08f8c1d07c505260098a1b14421b8c4a7873f0e0217dc3ac889105da1ecc3da8143143e1bc446881458e7e22444a78a1b13d210d43ee825b060a1b740af4143834e05843ff413f901a0d02057ca1309da02bc2e640ff8c9603fa07ac3d90d1a192c471874b1b3e03d208cca2306de203408c40f58dea03d2004c9e7001103d61aa890b048a074c07a413986f204e2089c31b022504e61c1818d1c76044e186821c81ff1d2c43180f58706071410e408d8026286c00a8c2d183a2ea448884c3142a329c04640bd8942241432b829e815724440fd868d01fd023663e808c80cb2874032805080f301e41834075879201d405540b184de207405840b584de162c0fa409b913e224403f4097938a18b429f81388027004c5108a23142a04fc04b8423129e16fc148840e812f004c50f865680df28744d684f109ee03c42a6816280cb220c30f40338d1a0fac26580530c9608c2016ca1d133a1f2c12b889d0291004e511806514322854410814d104a28840ae813f0552287c05a8a1d05ea284c0f3811300260dd4185817b02c5004e511809b029a00cc50c815d00ca) (ReplayFast.packedGroup 6 0x28840b48549030e012c03540579422023c50e8339009a285c05b80ed0d56002631a860113d20194031889f069e1d6402b8067143e108c2c8877f0f3a2884067818b0a96038c1b4800901ee1cfc10688bd083e17dc492830480cf0e44510406594221f745128007142d012e50f8a1d049a012c16e40639442018c51287dd1382032a031ca11000e285a02cc1410132110202bc8790f66062440d82ec80a31cfc51283b10fba016432386490d75013650b8013142100de04f860b01a200da015ca1900c200aa01eca110026285a01bc0c70f1500d650a8035009a00f402b8a1306521f9c01a809d030e1ba401e804d144601441ba8641138a1e841a782df006e0fda02bc55b0abe09f45104035830e1ba401e804d144601441ba8641138a285402b803d067221640268641006a25e417c825905a100d650a804d0a7e061c374803d0672271401a82cd0132146a01ac339138a00d412f8a2107ca1bb202bca130f420d3c194808f07ee1f9c16f803782760c5c50a8a1f084604540b780370591014619c89c513020ae428c87c51426027402b404d807a013402882b906721ba43e284f703720caa028c03d009a0ae419c86e9030e2714031803d009a061c0288a2280c7287c0b385fd0f8a284c04e82d100af14fc01a405185720ce43748641138a17f41b787c51426021404e853f041625f401a404d807a0ce442c8a13030e2854026833910b2284c29f89c502f60ecc44f83d10fce097c1ad83e5143d013617d8a20807b1ba432089c513d2285c50880070026150401e821908ce1fa43f5829b0b2618a432d80dc807b15044e2803d1446285450f811506ea108c51082c9117a22fc01b841f02b205ba01ec54d0fd60c5a00ac015142100d619585f5113e0b32019cd451a621424019402d983a01a450a40158026005450d400b8016284c2f68a208017365c1f58d45000e37040098a1b002a30b4653808f006a100431386e9005a00f41ff804d143e384c0318c7b037a002c5108e25139e21dc02885e5175634c402b831905ca0cb42848905109204f428b851d03a608740e2838310c61d2c32580531b021f12031c04d143e00f41ff802d006a365c1f58d45000e37040098a1b002a30b465388d11b02288471288771756130c18c806300ce01c43338a150e4e01bc60e8d311222319411e83a306ce24141c780f480c700d401e8a2110ee2eac0268a1f07fe00b40098a1b002a1ba40038dc1194e0144032806300f101967098d97143e23446c083eb1a8a30b426183ad1a620b9428484cb0a2e0c645108e2500ae14740e9821d038a0e0c431874b0c96014c4828c650cd5015e4a786e9068a19742ef83411429014639f89cf06de023c04d8421050e1df42be82c706c9013601a8656807b001c0478a1d0f8900b60098a1b002a00d437486270d62365c1f58d45000e37046168ca7138a03ac2668465075a285402683ff0a8600f40378d3105ca14240168e1300a23604265851700ca019c03d8667012e1c9c1208bab183a14f4488823d120a014c325874b04c2015c713886318ca0e0c5cc811301561982032c04d0026286c00a80eb006a0144510899d0f96286c3748627129e01540f080e10b2609b432e81f10cb21cca02bc35901c10146003808f0f8900b60098a1b002a001c50a803d00de013401a808f0d6237040168007011e1f12016cd9707fe0fac6a28c2d01d613341d68ca71a620b942848d810996286c5cc81670e7a26742328c650cd62414029864b0e960d540168667012e19fc2d38bab024a307405580e901c2367c14c8e2700ad00b66328d8114362e640b3873d1a621f2c2a183ff01d627146cb8d45194e01b4713851d00a200b460e8bab015603a46cf829900c9015e37a84d90a3a015a032c6f509b2015e48582530271014633a861b00a2184c0d888851136019201ec04d142a00f2016c02d0a72063c0fc85930c5e13a2026c007143a023c3e240358d62365c1f58d45000e37040098a1b002a30b46538a19006a0ffc0268a211c4a17b45d5835d09860a7c0cc89050a12015c4688d81099628540378d3100a6192c3a5835500ea307448840759b02004c50d80150bda2eac2618d9707d6351465380771b2e0fac6a28bab06ba004c6538a1b002a130c0cc85091b02132c14f890518fa1cf407a8b9900e901de70988630586074c10e81c507060e2c71b8e390cf224ac1fc86f5030a0bcc0f940758296028a037c119050d015e510873f0026286c00a894f006a26744e080570b6a19a4084871305ee12a427b827d023a049202bc013143600546168a210bda2eac01a8007009a01bc60e89111b2e0ffc1f58d4506ba329c26181990a12360426587cb133a095c0678a15053e24147128c7d011e1ac46e0806d1c26145c5cc814b014602fc325874b10c60b0c6328d450026286c00a8c2d194e03f408f8d9f0dea19e41c581131c76098c1a2800304a619d4467805680df001c04787c480db1cfc4a7899d0f96095c13d83bf00de060437d813f05dd013601a83ff18fa1ac46cb83eb1a8a001c6e08013143600546168ca7143e384450a8a211c4a17b41cb8c1d1756072c2618911053e06644828509007a01346c084cb1732145c0a5851d0146074c05f80fe809b001c04787c4807b288439f80131436253c50f82f5135a1c94003808f0f96008c4e08269115e)))) (q (q (ReplayFast.packedGroup 6 0x288c02d8a1d0026286c0118a13001601ac055400b809637040118033001600540098a1b1b2e01440184033809600cc011805b001628743a187570eda1da450e83cd002a004c50d8a130dde13e404b836b0a4e164c31788050e92183408380b1063d012e4a78a208067016c50e800b079a00540098a1b0046284c37784f9113a1d0c12b80330046284c0098a1b00b6287450a84f900c2017402f82cb06ea012a019c4ff0b061dfa018c05b1b0228741ff83eb0026329c00a8ba909860eb469882e514262e642f68e27053e24140468032804728540058022804b005461680408047016c50e80131436288405780b908ea008c35a86c50d4e009403c8a1f084602fa012c0131436288402d8a1d08f6141a011c0131436288402d8a1d08f6141c0098a1b1442016c50e80b908ea01d403880a5002a253c0378023144201bc0098a1b00b6287405c847500ea01c400a894f079a11ec317852709261cfc41f8843004a28840098a1b002a16d4239837f01250096078808b071a13c404485ee8047008c27c86ef031e1d2401289010daa22ac359856d0aea12e2011ca2100de004c50d805b143a02e423a807500e22844018808f014a00544a78e25079a042c39f825703020c4401180151442253c0098a1b0dd216fc070869f03ae048c07840238046013404d847305da1ed403240238026329c00a8bab09860a7c482805b143a0ffc1d680791c2636041f58d451a620b9428480530032145c28e80230706218c3a58d970c9502e602d807b143902be02d8a1d0026286c510847b06ea141a044c6b704d5016e5118a151422044c08a808f00b6050409d823680b7002c5118a1106720454510805b143e02bc044808f05a6253c05c8a2300b6285450f8423081d045651085ed142502465118423001a1094204405b801602cc005811500b628844a781190122284a08cc1130016004c50d8a11011e0ce44a785ed01860d4c509844509ee1bec19341158016004c50d83531441018e0318a12822728540048a22805b2ea400a8c2d183a01040098ca714220234200802c821700246e040899422111404483030d85041671281048203145c08041098a3a0412080c51d020104161de802282030f0c01140fd802a03f4508408b8116054a06aca11002a035207fc14f143903162cf8a108017288c0058a10806300c4035828c8047008c06281ec81f721ec09440f783f6285a00ec1c1003903d600a839c8163205405840f38b5e288a015c05b005503b609f8a2281d7066c1878a2480db01b4508408d811a2842074c5191421009600980251449039e00981f081c7004c0b88a2481bb06cc508403180622842017ca11005e2892069c75b0669034604e8a11011e175a011c0230439033e16384448027004c50840cd98ca0eba065cc6508d9008e0ec8023038901b6011806c80cb0194512404d809a2892028c0511449019e0338a24806b00d451240c7938a2892048c0911449031601181d2817f0b6451240bb85be289205cc105144902de3e58a24816b008c46840b389762892057c0cf144902ae2168a2481531f2c51240a78f962892052c1c7144902860118470813f008c451409788fa2892049c305144902261688a248103008c234407d917a289203dc7cb144901e64578a2480ef266c512407593be2892038c9e5144901be45f8a2480db28940058a1680cb07d412d40238046288a02bc0810199015644f889107a1008e0118a14809b023c03f889f0db1008e0118a110016285a011c06500ae2844392806f13321f2c0368a21115e00f450d8023122a21642fe833f0982101433b8463058a04040268775142e1d4c05483ed0756277c09f817906fa0acc0628695072607d432c8655095d008e5108a111382019402b872500de26643e588af007a286c02a8a13142e005412b80a907da079c01189df0f361bbc097875305fa05e405784ed010a164c2e6837d016a0dea037ca171422002c02b8a11004600543e58a21007a286c03280a90c6a0ae419c806d115e015428c832b1426227c4e087f5025e285434381e70dde277c3a9841d0b261cec0e784a480af015c00a8a1680af28440368a1d05720ce4032803d143601c428c832b00de227c02b40719422002c50b406f807a286c510806500aa284c3778a21129e22bc4e08131073d00e650986ef0071003e0078011014d01b60358a1680cb019400a8a1680cb01bc50f836f00ca1e6c50a4065944200f450d805500da284c03289c10dde284417f86890bda27040f2849b054a0b1c3ee83d080df287c1b7803d14360212036ca1f1422285c003800b0bfa04fc50a406b800e2842034c7a104e1019e4e0894d060101964bd898306a1018e0c787f102e9015e50984f9097613fa028ca13057e049a026ca1d10820f4a018c00708f50026004804d143500260188a2513d20024509856300c6285c02686350612288429d843680970bfc3cd40319422001c50b4009942200245128007142d00264f4800900ca00c45108475142d00c65088007142d00265088009000e285a004ca1d00120adc15d803100a22882018c4d3143e108c36980e7081d002650b86350c02284450e89e9011e01940338a1f084616440048031093a15942b38150801328745088639142e023c3558067143e108c3bf86350c02013419c89e900ca018c02b800901e6) (q (ReplayFast.packedGroup 6 0x284c2588a208037286c50c8a15005e28440058a1b143201a4047801b00ba01b4026401b9422002c50d834f011e00b450c80150dd228540148069005603ec00d83750f360bfc0278a2104a20f6c2df803300d600ec06b859302ea194c02b80e6805f284c0208017805a00540148069003614e41ba879b05fe28844ab802e802328440088017046d002650a8009144500060008dc1042201c4116406f800209e2036c0010151008e000802280d7000403740678002019a01ac001006901a600080c680c700040818a2480c3000418b405f80020d2a02ec0010175016e00080b680ab000406140538002141a028c0010165013600084128093000423a40438002062a020c001014d00f600080e28077000404b403780021112019c00100f900be0008376805b00041e6402b800201ea014c0010525009e0008742803f000403c401d800201da00dc00108d500660008456800f000423d4005835e2842000ca230002002c50b4001944228540038019000a056401e8a1b1422203409d81410bfa284c377800106ea0e1c1d384db02fe28744a781e50c5e017c0c785d08003001c00c8a11000a20342fe8ba9098600f41e88349069a30b400d8ca7013e319400080dd08ee065c00e83a301e62e64041401d807a28440038005101a17f400d8001016a287400c801d013e007c1d28e13072a38dc6e083ff1b2e329c5d484c3185a0c64632866b120a36041238d3107b2192c3a5803b008a132c28b82610209007e0038a11000a20341e8801d047e0a743cd4001807a001c5088005101a17f450b801d0002286c50986ef07a2227c50f82f5003e00f450d8007003200140ac8a17142220342fe8a1f003a000450982f5031e1d4c37783d1113e13cc2d883a101a5007e27c8062803b001409d8a11000e136c50e801b101a00f450d8159003217f450987530282154c04084d302fe016c0f2862e8033005450b400780d6285a002ca21000e28741ff8d811b2e00f46538a11000a0e241b783871c22167450b8c650196002c0358dc1142a2e6402484cd005a00ec3358905008a132c28b802f0e96192c1ec8d3104e6009c153807e800b00140058a16800b006c5088019026a007c00e801b000a00f46538a11142e31940ed878f183a2e640f5401d98ca0d8421f8c2d00322eac18c84c314260d3c508808f003604d421d842f081e001c50e83ff1b02365c002803d194e286c335803b120a01142658a1700d601846e085fd10b22044698833d0039007e509834f1422023c00d81a5142e01ac2fe80ad10b100761ec864b0e960d5401780a1083617ec077804d02ee010c08782708033285c2078361087e006400e8423142900760358dc106c210fc01e8a1b0dde30b417f872d081e001c50e83ff1b02365c6538a11143e26b43928a15183a2e642b587550852133410f83a90082045c69882e5003a023c1a7804901f603ac24883b5036a00da00ecc1d1c222ea400e89050942132c28b802f0e96192c1ec8c65005900660038a1d07fe36046cb801b007a329c0d28a1718ca032c066806b1b8228540148049068210a45d48e111a62130c172866b120a011400c83d90065006e50a803d1436014402e83ff003e36046cb80cd194e285c065832d120a08ec0358a11144212c450989151a6212842658dc1143210046328c7b00aa2eac26185f30f1e0f64325874b06aa189c029801b07a1007e02e8051007a286c50c86e914220ae40748a130a7e23241d9801f09da00ac4e78a20805700ac133810d0c4e285a02ec0071439015600a8a16803f00f450d86e914220eec00f87c480a3002c50b4005800a002c50b4005942a001450f836f00ea284407683d1054a1e6a026c0db11ae037a024ca1100d217f201cca1f08461b440888048803f02745298050803703b40174005944201b40448a11003601cc50e8075000a00f450d8915025a008200dc039011201d450a801b000a288400f8a168073002c50b4021929e284c44e86ef09f207940c784ff073d007e0398a1d025a253c392803d143628444d682f5004201cc50e803d1436007c50840218b1a008404785fd069e21643d080fb009a100c138862f01920f942b54021929e284c44e84f909fe017200fc0cf0f9a099c2fe80550b26284c2af80388037006c00f88d5119a0dbc50a8a210e7e129450b800b0b8e03b40a082270aa9007e50c8656803700f42668073194e195c14f8905007a329c60e81cb033202246168d31017a384450a8d8100ea370400d80210182007c508808b18ce2e646cb80410996145c017874b0c960f6404682f3011e06fc3cf408b98fa38446988d81185a370401e8ca7075e0b942508a171b2e01042658517005e1d2c2f980a301b1022600a8a1680eb01ac50b40739446001e5088073000e285a039c07301d2002c50b407385722844007803d1436284c50b8015001624a427c86ef013a02541e88705074e227c1528a190892188405a853b143e288417a894f0c5e1742038cd3101f101964678a1680c3002c0358914808f0ffc493401987b2006201fc03f1c720fec47780e50542011c06d405d900a034c07a405b900a0ab4039853504f5014e1a785ad142501460688284809b149c062404b87fe0062019c5170c961d2c01740319c221d2c11c802f9c4a288450f8e11072e0422011c013194e0b940178d308017) (ReplayFast.packedGroup 4 0x6c5108d3101fe000c1ec840b00ca0554000401b80122844108803480330024508834f011e0c72002ca171442001c0028375142601bc029802b143900160048a1100362eac1ae8b99099a11741118a13011e1ac450b8c65002a004c011866b185a329c00289050032007402e8211143a360450a8d3101ee12841ec804b008e00c200eca110032285c00a8c2d000a004c653800718ca2e6450986b1175600740048a111426023c1a7831c803b28746c08a1501ee016c50884cd17560d7422e866b0026329c4828223004601145098a1f003a1ac402180611c4e01a463e8c1d01fa0dcc7088a1f005e154200cc0091422284c1a7808f144200e40048a11003238945108b99099a2eac1ae845d18ca19ac50b8013194e241400a8c2d000a088c011800714260d3c04786b100ba018c1088085143a360401b8d310942285407b8753025601540298e13007e00ba01cc31d142e28740368048805f021c01740359c4a34c41ec802f8036012c0238100801f28440048423090a003c1e8829d04920242015c0091422023c194805d09d500a60098a16803700246e040198032004c50b4019942e288c508800b142a286c0048a19005201a400d8a1d067200d4015808f069e1e84194805d07ee00dc15d806100320abc50f83b7084600e4117854e8057))) (q (ReplayFast.packedGroup 3 0x7c51040078026285a001ca21000600a450d4003942e000c50e80070012284419c8a1514460c94006801109a6024402c82a306c5001e5088003143a288c50a8095013210941f2825f001d000e00380151446285421180050dde00641ba803300d6000c00285dd03f1000e01e8417000607e200cc00700a5000e2d88002802b005450b400194220024000834f011e0c7450e805f1441000e03386ef00de009c279826b071a0db447b890108a100065088009142e004c6538c650196006450e8027099a19ac482802d04ae0ffc6c080cd0046384c50f834f011e365c0028a15183a005c0128c7d0be6028c022821101f6) (q (ReplayFast.packedGroup 2 0x2450e805f000e002450b800d143a000c60e81cb194e287c0208a1b099a2854002801703320a7c4828045173236047088e2700022ea411a802f06e6319406a400d942a287450d80050082000400b8b9901190026508800906722164003800d1436000c50f8a2100de0054028894f02620082006c003143e) (ReplayFast.packedGroup 0 0xa170016001c50d8003143e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000080a000000090001000000004000040084004000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000080a000000090001000000004000040084004000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000080a000000090001000000004000040084004000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 86, 91, 102, 122, 156, 172, 175, 205, 207, 215, 234] 0x4000080a000000090001000000004000040084004000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
