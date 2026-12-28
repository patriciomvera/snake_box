import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x6604c)) (.fork (leaf 0x1722c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc157b2f4)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a83d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xdd5b3364)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x105163) (leaf 0x122894)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1f63cc758e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1298a2)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021c434851) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc8589310)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe37a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1822c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124898)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e27c4780f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc70881)) (.fork (leaf 0x16e2bc53827) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf05d9256)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc4d82302)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba3544e895)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x145e84506))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b924c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc54831) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1422744a81d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x123896)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb4561234)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x420740c815)) (.fork (leaf 0x15e29c4782f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x121812)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de39c678c7)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe65c5250)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdb5af24a)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x1161a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf45e1258)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x73066)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f23c)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc53837) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdf5b724c)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c336)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10f18d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb255d2b8)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xeadce252)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 9 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422644b889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431823) (leaf 0xca58d240)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a2444688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe45c124e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e22c456831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2844f89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba56d236)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c470881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf25dd256)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c63897)) (.fork (leaf 0x10a16f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee35c5b897)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12781e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19426845)) (.fork (leaf 0x1e22c457831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4246)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb6565234)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xce595242)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1de3ac678cb)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe75c738c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x109151) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbf57723a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x5702e)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3746a855)) (.fork (leaf 0x1de1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6d05a)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11e88c)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3785f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12689c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d439865) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd159b244)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb155b2b4)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e4748b9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee35c698c7)) (.fork (leaf 0xea1cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1101e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x120890)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x13623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe3dc024e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd85a9248)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c53867)) (.fork (leaf 0x14224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb956b236)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf15db256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f88e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x17e2dc4f897)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4c821) (leaf 0x146685508))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba24c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xd4da2246)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb5563234)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722844c889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcd593242)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744888d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1a233c668cb)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xdbdb035e)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11d80a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x4e01c)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10616d) (leaf 0xf55e3258)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b4558a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc3d802fe)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a899)) (.fork (leaf 0x102175) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd2d9e33a)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a473867)) (.fork (leaf 0x11718d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb355f2bc)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcb58f240)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1288a0)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2e45a895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x142854))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbc5712e0)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x5)) (.fork (leaf 0x10d1a7) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12c8a8)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc758730c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17e2ec4f89b)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x148689288))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1121ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b806)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12b826)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcf597242)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1101f7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023846f8a1)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdcdb2362)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc05792f0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x5b036)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11e80c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12681c)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc32855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xd0d9a244)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c69897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x120810)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1e63ac71863)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe35bf24e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c456831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd7da8248)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x12223c46889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149862))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf0dda256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11f80e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3545a895)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x146685286))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b9370)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd45a1246)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c638a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb4d62234)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22644a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x121892)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5388)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d452895) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf4de2258)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x79072)) (.fork (leaf 0x1d62bc568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc357f2fc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd259d338)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c718a7)) (.fork (leaf 0x11218d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1111a5) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1722644b889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcad8e240)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d239471865)) (.fork (leaf 0x15a2444688b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394668c5)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128820)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce31c53867)) (.fork (leaf 0x14224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbbd702de)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x20238460881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12c828)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3646b857)) (.fork (leaf 0x10c16f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc758723e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12789e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x10f1ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd219422825) (leaf 0xd5da4346)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6d66234)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xeedd63aa)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xced96242)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe7dc8250)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x5a034)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12d8aa)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x72064)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc2d7e23c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc53897) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdedb624c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x140850))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd1d9c244)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10e18d) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb1d5c2b6)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e46c8b9)) (.fork (leaf 0x10e1a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xea5cd252)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x19222424809)) (.fork (leaf 0x17a2b45288d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc9d8c240)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x10f1e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe3dc037e)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4d88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c63867)) (.fork (leaf 0x16224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf1ddc256)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10616f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc658523e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1be35c4f897)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f891) (leaf 0x144858))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba372)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd55a3246)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb5d64234)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148860))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xee5d5254)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213425845) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcdd94242)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1da3ac668cb)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe6dc638a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xdc5b124a)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11d88a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc4581300)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2d44e895)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb836e)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422744d895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x123816)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a804)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12a8a4)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xcbd9031e)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c629c51883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe5dc4250)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722d452895) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12589a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x85)) (.fork (leaf 0x1101a7) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf3de0258)) (leaf 0x10d1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc7d8830e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17a2d4568a5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x148689510))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe24e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23746689d)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xde19c27847)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea19422825) (leaf 0x124818)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb7d68236)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12b8a6)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xda19416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x122814)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x129822)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xdd5b324a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x5d03a)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xf7de825a)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3e39d819886470c8c732434b8646398a145c28b14050d1e47e88fb142d0ce62218436866f23cc5044335861628120f8c1f10e56281a199c53d09f90cc62218432865f16f40cc432985ba2812145c28b14b60a32193ce4f08923942191ce5f0396398218ec31d13e905ae0b589f88643042408e8198863f1f0c3e28a16863b156454d855686371d1c504431998fe06ac64043178f6a2ad43d942df85be280a10fc21f0432064a039c0730a26280a18ac9f90bb618da189c2b70566065a0b2c16513f10c3e35a82f085ff1edc55887ba85e31f1c3e0819885db1dcc4b587b285d315744fa42d990760b62173ca0505ee0b7216fc15510220b6641f819885a715844fa42cf88ba10ba166c72511fe22fa165c7e30fce0652160c2f713e90556501880d02aa204215dca05044a088a134c26904d6065a157ce7d1d19081e1038ce0853b081c66f429b840e337214cc20719b50a5e1038cd883a307445fb429583a22fd2148c1d117e50a160e88bf0850707445f741e583ca2fa2140c1e517cd09fe0f28be484fb07945f1427983ca2f820fcc1f9179509de0fc8bc884e307e45e3426783f22f12131c1f9178509860058bba84b3082c5b4425784162d9a12ac20b16c909161058b62848707f45a3420384062cda120c203166908161028b28841f081459341f59632083c0fa8b0a847f083c583423d93de171211dc9ef098508e64f784c0846f0be450241ef83de1cb4503422b8e8a23b2111c2ef05b9085e2cb8599142d0856503872311fe2302109c05903250836679874719e9081e66a800119ad05860b089f880632804124803104a1080659f8b4103ff14444fd407d80fa27f20fccbbf033e2f020f2cbdd17be043608685e3141104364fc810d13f9074e5e68a41179d07465f581c317d9073e2a489fe81972eb45d58b83147a2e12005c00b17322ea2005c2130196082c5b5820916ba081c5a68203167a074c0e881e503f207fc0e7800b1d163a24566400b80162b6a0e7c1cf15d107fe0ff8af283f307e458041e583ca2c420e8c1d11641074e1008b2e8197082c10481fd040608145bf8b8116de2da45ac8b5b16a22d2459b8b29041a07d40e98b0916162c1457c80cb15ed083658c820d1629084e105820903fa2e545cb8b83170a08445bd8b6916b62d1c59f8a35168108465c28b8316da28ec5b7420f841e2bd40cd8af6841f074c57c420d8ae627da105cb5f03522d82104c1fd040e2d2a0fec209041607f40fa81d316362c7458a8b0916162c1457c80bb15ed082e1028b2a8413080c59c4207840e08141008b2c840f080c59d42059646000c592420396620674599420183a207f458f41d183ca074458741e583f2079457f41f983fe07e457841ff83fe08047448e87159508060058ad883ff073c57341fd83a207d458641d183ca074457e41e583f2079457741f983f207f47438e85159107f60058ad683f3073c57241f583a2074c57d41d183ca074457641e583ca07d47428e83158d07d60058ad483cb073c57141d383a22bac0e981e51d0239fc56141e580162b420e9c1cf15bd07460e881d31d063a0456241d380162b4a0e8cae1039f27c456e400b93da2b3a004c0091502002a0e6c00914fe002a0e5c00914fa002a0e3c00914f6002a0e2c00914e2002a003c00914aa002a002c005144e001a0e1c005144a001a0d4c0051446001a001c0051442001a000c001143e000a0cfc001143a000a0cec0011436000a0cdc0011432000a0ccc9f313de284a0cbc9f113da28420cac9ef13e6283a0c9c9ed13e228320c6c9df0015062e4ec800a8313271c005417f9386002a0bcc981001505b6440800a82bf21fc005415b8ebe001a0acc75d000d055e3ad800682ab1d6400341538eae001a0a6c755000d04f63a8800682771c5400141398e26000a09bc711000504d63878002825f1c24005412b8e0a002a094c7030015049e3028006823f17fc003411d8bfa001a08dc5f9000d04662fb8006822f17d400341158be6001a089c5af000504462d58002821f14e4003410b8a6e001a084c535000d041e2998006820714c400340fb8a5e001a079c52d000d03c6295800681df14a400340ed8a4e001a075c4f5000d03a6279800681cf13c400340df89de001a06cc4ed000d0356275800681a713a400340d189ca001a067c4e3000d032e25280028177128c00140b3800e128400240af800e127c00240a7800e127400240a1800e126c0024097800e12640024095800e125c00240938006125400040918006124c000408f80061244000408d8006123c000408b8006123400040898006122c0004087890a0022042c46d0011020e23380088103107c004407f862e002203bc211000901be105800480cf081c002406583a60002031c1cf000101860e6800080bf044c002405d81e6000202cc0f10001015e076800080ab03a4000405381ce0002028c0950009013e0448004809b021c002404b80be0002022c05d000100d602c80048063014c002402f80620002016c02f000100ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x806122841104020904107823f085913ee2e189fa89f3370411b8dbe825b21e44fb40f5833e04b408280f48867365c6cc83b5086513de0ce850109f90e6e1cd82e086d7282c221836a86630cc45054069833a01ec03444f5838a213444144f3833a01b403444f190ea27da199c19d066506f610581bc89df27d42ad8a9105a513b64fd867f152619f2275c50d03521afc42a853a89d318ec4fc442f885e282a21bc4371415139e33d89fa89cb19e44fd4287850e280a271c0010e2d13860e3898289bb22fc50344d991ee28220e5c1cb1391131e0028760898b23b4504448391ea28220e6c1cd09050b961728a0485c70b8c50244c385c22812260c55913e912fe2ab89f4895f156c4fa44ab835214ea253c813140512964078a02894704344f985ea83ab00040ea44a19022280a24fc1c5110512763d18a0089371e84500436986d2281a24cc19f01e90a261448a02851f0a3c501428d851a280a24bc19d00d1033606689f4849309245004033833600ca123c24714010dbe1b78a0682c7058c4fc405b8006016a24ac19f0b61068e0d189fc834b06944fe41a1834227f20e4c0070391069e0d389fc84a30944500424f849e2802125c24b1401124e4608a068923230c503448f918a281a246c79b1401122e3cf8a00891319dc4fd44879176281a218c431141512162c089f68903067427e447f8b0a27da23ec57b13ed11ee2c189f688eb15f44fb446f8dae27fa138c57f13ed0026004848884ab281c07f8115022208f2102c27104aa2ed45db80cb08de09545da80cb17562eb45db858f17362e7c5c4820516da073c5b7446f93ea2e645cf8b89040a11b65b68b6f013b0274502425597320952235c9f50dbe143c174446993f204040b7816a88cf30b43258c2e88c3213442a8a16885b10b458b425584aa2e8a193c3271ca9117e1938e52840308045a1441188222d4a01aca01007a00d4125445b94061c9c432880c88b31e7450044559c6a25bc71b426d9a8e09b46a444539b2e21046cc406f94020924037824a889f00140cb444d9976082c65c444b991e31cc63544459a8e1f246a44433909e285a16dca0505b628e4172424d849a280215ac97714110ac6500825114560932130c4e113ed05a60b489f884af0b8453282da848720f441c8a168423102409283d4841727fc37e89f68413280406a80e90f3107f63108623032907e60cd84a683cb187c30c819483a727ec33f8aa30cf507462dc867680bb01740328192814b0ad41588a148017074c21981d103ca080c5ed81f904ae090c00581fd0412082c5dd8bbd042209845b78b6d175a2eac59f8b41014a153c4fa4261968e2d6c1308b6f175a2d442b289f684c32da45ab8b6716fa2e445cc8ba48487090c5bb826101962e3212bc2610196095c5c88ba700162ef2219c41d1809074e60b8c150866074c603443384062f5c140829504ef1074601420384ee10cc12a8ba70406095c5c94433977209545cc8ba284ab080c5c78b8d042208160fa8b72840707d41218b7883eb095421984450406081421681f4888b08045a2443388222d52216c9f71626138458a442b998e001c66444299a02001468144259a1e10946878d1104522812212ca010ed23442211c9f71b9621e46e64421884610845038e2f12ae38b2211ca011c5a0fc471744219c5a0e2c7174327864e39441d48e4e864f281c1938e510766393a193c3271415107e73681cd1cdd096673a80091ced095e1218b7d04b210441048b588487095c20f82010485107e2088b5684032cfc4fd8b41040201cc4fa441d97f227fc3128bfa841b083450444198b8219da208cb4f00fa2d42207cd411aaa355c6a38d491a7629ac699440d8332102e0d48196880300041108400880b1ecc3de84d5080606643e68a1688071f2c1ff440183be07521bec67d13f50be64fa82f905de0df417443b19c260ec470a43ff8fa206621fec94912790fce1d583f287f71d944a3893c84e709cc3e48a0087ef27e44b9831507ee1d041fa43f7873e1eca1fac31503290fce3b9832881d727e431d811701d606621f6ca0711822ab446143d9879e1adc18f43d79016280a1e9c67513f5045e4fc8389022e18ea1e7c6bb0d7e0bc21e4c27504de065a1e1ca01007a09d412543bf80f2065a1ddcc7f19021b0c4fd43b59b2e366415c885714050ece22283a9140d0ebe21a8a0a80cf0a9403382a8875b223c448819487571d9450282f714010ea64d089fa874f27dc2bf80ef074b16240cc43a385ee08dc1d0c55f13e90e7e3b7877103290e7619e833b03250e6e43c89f68733280c4088aad102503be4fb857f01de15ea1cbc80d14050e5645e8a06872725344a48951140e07ac12443919c26240c70a438f90a621640cc438d80060604040805a87170fb44a78a00871318dc4fc41b198fe06c464043878cc619a450b438588f228121c1ce5708c63962193ce4f1ca20c9c4ca8a0282cf290c0b34381920a242450b437f913622640ca437d8a16280a1bdcc33188d0de64ff86090dad0dde40a8a0286eb1d144ba831686e710f450a4371876a28521b2c7db06c90db671e81c71c7d0cd60cc873b066a0c5a1b5c325086d0ae66cb82b91b310d9e7098e15121e24440cc43658b1a220a1adc60b12790d666b48d7e86af375c0e28dd88697396c1a5435585b628121a9c3250861)) (q (ReplayFast.packedGroup 6 0x41c1cb463b8e36138a31cc231045a064a31bc4d50f6d18d667181f119c918c66df83071b81189e67181ef19c9189663f86bd1901187e09682ff09aa27da2fec53b0abe14f46db853f053617f230dca870935186609687b709be27da066c0730a1e033206dcbad1756036c07081968c2b047c1be460f875a0fea305c19905b21ce441b44979b1e3692035c06b092d181e67181ed19c9181602480548c070bc40cc87390f79180617983288bff16e40ca45fd8a9e37ac2fa85fb9bf217e67058e1a8bef1d144b587bc8beb146c211832308be09dc1a582588be728142618a67065117c662585ed98ba31ca25cca01097217b22f7c4d712e61ee22f6c94d08b22aa4245437589be0dd22f5c395023e123a256c4ad03f117a625b85890741179e5038947110a174a2f2c3dd0421178e5018727133e0e5a2f0ca010976255424645dd93ea218c25d85dc8bbf162419045dd93ea143c37584c08753268c1d48a0282071224081837c8bb31f5c3e98a168baf27d42c3850905d1174e50385970b41116e17f8a0885f3280c4cf845a85830b0417b858705f1173e36e83788b9b026404d819283db07bc0f68a0287ff0ffc35e86c10b990ffe35c86c10d861af41ff8a168b9b1f540cc45cb869a0d8421b41a594020f8401f82488347068c52181a48b8f061c0c285608293050c51f814881cb280c0f482b3051d038e07280e31429171625881f88b87186c30b81948b7701f423e45b18de21bec1a345af81de09c4074859681d71ecc3db813d01d512ce25981f88b5b227450445ab8496296412745a981e2042424245a793ea142c2c382e8856b0ad420485a583320bc439d87bc8b43281c24784910e46167e2df819882af12440ab83948b3b222444581948b33280c28684e7021e12822cbc8ff1202066227bc51509ed07fe0ff89f482cf27e40b38164837306e40dd8a148afb280c2be856b00e20a2a2c2c1dd03a9015601b809b024600ca029c05500a610ba2c1ca0b08ba10bc2c0c187030a064a2bfca01007211222bec16f02e60c4a24cc1df032603e41968185020b041424c457b827e29240a0456b82de05cc0cb4449940207ac1f5824887530ea42248a068acf27f408081ad034515962a58480860f0c1c4328a028ac308cc11a819282771cfc2714135827604d426241ef83de1ca4500455f9b4a369c15c8d8b1ada35da2aecdf31c090a666f38dc30531156e6ce8db08ab335cc6c645579ae6361a28bcd4d1ac1144e6918d368857348c69e442588561092288cc85193114066428c9e86cb0d9463744fd98b231ba266cc5918e90a0e1418c4684c7098c612444d98163092214c263183d0a5e6058c1e84fb09042268d4e848308342148d38841b0834120827d052e33aa106c20d1a49090626682410a2e32c2266c42d0a26326a216c41d0a22321a20ec3650a0231c21b2c36509fa316a1b2c283085a3122141c279083a30d213cc26305063082131c27904c630320e2c85f038a0d92206c2750f9e1f64137840c88cb185c445819f0bb616e42d844218e02133220fc9bf0b950db64ea89bc8683275436341c193aa17ba0dfc1c1037d028e0e080a2850311941a041f583ea0a02107c1f5173e083c2108bb284f307d413c841f17410c9e1b683268a37146c19345559c2238822a9ce0f1c4115467088e1e8a9f383c70f45499bda37fa29fcded1bf914f66dd829c8a7736546d545399b2636aa29bcd951b5114d66c98da88a6735a46c045319ad635fa297cd431ab114b66a28d588a5735146ad4529852234ba103cca5040d149e65382068a4b31f46494523989e3192290cc5118cd002e0058c40852b002c61f4281973e09e20fac28103ea2dd2140cb7117150966733825884ef399c7354203840630a211fc203184d002e101800b1855081611f8c0e8407148413b8295050208141018bd88a4308fc609451d847e304212cce6904b10c8e72e8322864f392c193445f9c92117a1b6ce2b06d9146e714836c8823389c20844239c4a104214ecdc905390a6e6e3829a86af37141ab84231ba10d5e1ab8ddc889b34d4214c20d1a410a466788290850b33bc142427f99da09fa212cce904f9083614b84250852339c1068cf6885310a46824425884a344a103ccb7040d099e65a8266848b32cc122442b995e090214bc517052e10ac656844d197910ae2158cca8a2f325c289cc830a2331b4280cc5709fb3114216cc31083b3074141c263181109e65d8820e84c7108420e828304f22f445d78262883b10745fe4421973a107e5b88b8684032c1410042af9606080212cc2af04b2107c739425984b239ea157c2af0842107c738442184b239e21b6c36d1c761084719436d86da390a208c4111c721084718441186da390214ec29d0846375214ec3571bc10a6e14d84231ba50a6e1ab8dde85330a642118dce85330d5c6ed429185220a641068cfe853310a46864291884a346a142c2850522083467e42918852342a142c4251a3109fe13f8285041a33ea142c4291a1109fe2128d1684fb09f413f820d19f109fe2148d0684fb109468a4207840e09f42268cc484fb10ac6694267853a099c2268cc284cf10ac6684245853609142268cc0848b10ac6674241853209042268cbe848310ac666423f847e0a441028bd504fd08fe20e8c00841f083c142827d04ce2f4a107c41d17fd) (q (ReplayFast.packedGroup 6 0x72a292c52518ee31aa2a2c1fb06160a92236c9f7173211b4065451d93ee16c42d7429d8a3a151213fc29d0a890916122827e847f08fc61d4549840630f22a2c5450a910a462a28dfa850b0a1430382911a611bb61428d2c8cab0a14695429b9b720a6a329c2b914060e3c32a8653086506de4fd86ed036e27d237fc0970dfd16662cc89fa89c7218c38340918122138a115c22b141113e64ff86f909f11a5604b86948c771d8c31d46198616186230fc30b0c3d078e0f081e28e171504378858b04e1173e2e789fe8d5b141c2b24339912e282c442889d0672281a166c2cd140d1a3e3e783c90fb2189a33bc3b90d590dde3478a0282c7058c4fc415982a6280c0ac83770ced18362db860d092913fe28a84ff0ac916ae2d58a00876711e41d98987075d11360f689ef0e5d0f9e212844c87c70f9c1f18a148e0f143c3834709873a0752383c727133e205a382c5b709111c0e6db829a8e03137c1c446ff940e165c2df84dc8dfb16e424a44e3811a1f8c3a184e28ce727e4339866a8667141419946738e7e19ca37bc32b065a064a369c6d3140d073e25481f8813b02740e789f48a7f147429f46f584f20a0c1bd817718311a766d083578d3a36d41ab4647922e38520d1c1a313f9190e32386428de7008400f80db13ea1a1c4fb46ef86ce2822139cd4704e63522271c3ad0e3e138a371c4451401156e6a38a6b1a910a662ad82988daf137c3db447988f2281236ac74505d90ea61d489fa845725ac11546d38b8225241ca422984521da450045fb98e6322218cc5450bf506c60d8831914290ec60ee825286e3384c70a83b106e11b4663f869319010606500824d14ae092a0bec17d03022852356c3b71412065c48786ac806b01bc01a81968d9b369470d8db71c160a6c365c5451bf11b2620481608d8f142c0cc46bd940607a435e46c38dba122227dca0709f6121a0f7c2a914ba0a9a0f6c1ed03de280235eca03051e28cc14446b38d66281a0ffc6df0a1e1302039c07303fd1ae61f086ae8d671374550848e8d63000c16181968d5f00fc0a046ad80060662355c74309c51aa635281028b43251c2d046a781fe0512352c6dd0dc6050a07fc0ff09f6281a351cd331aa2354c2228d1f0a250f96500803f07ca0922350c30305c9060e6168c2f02f6060c0cb43a58b0e0e92279c4df04e101ee03d84f286a7282c22183528a8727d42a182e88cc32e6406546118a9a184426d84b28c4f070c0cc461b90be21ac50b45fd94060ddc25242af855e198227cc54108dd115615784f90c4e355c6b38d510c35081622a8c1b13f2301c0bb8205184630da2fac2af09f2189c2fe453d855e17d228ec4f90a790a6631384f905310d5e27c8356884b115428e420d8c0e1092100c4550c0e08041068d3c84ff181c13f42858c0e0a12294c6070a5108fe22a823e8d3f1154102426384021154131420388aa080a120c4550c0e0804120436588aa08041b2441d88aa080420e427d84021154303827d1ac110a61008455085110b61008455085a3262141c45504020a0a13cc455040209e2065c4550402032a291c00b0a45148600585208a370abc28d4327855e0c9a208c2af0821108e15784228a93189c2a4453f8c4e14fa14dc4f905350a7627c8dbd05391a763138de88a8b189c6f541f18a8a151c0ca41ef83de07c4501469b940607ac17782868d33112c6298c5c8d2f24fc4a28a168d2b27dc05084d3074d1a4e36086bd03311a4650481990b2e1cec19b463b8e8218ea347c4a5155212820b1c163149605aa346cd47081a3522345c4df12ea1eca039c07313f51a26110822703250b8650282f305c10a2e50182f30515095e12b8a048d0f2eb42c78baa88db2db45b7846d0a8627d2107ca031ade0ae410740e59c26039470a46858ec61d9c0ca468388f2282c4e889fe8cb71d9449e463592062822318ca05044a0bdc16e42958dba27ea005c455052a002c0bb8c18801708fc00546279bc616b46f24455979a11545e680ff179d115650384fb179d0abe22a8a088403189c100865b13ea12f4157462794020abc02182008c0f189c50186070c6a280227ccdc11b7e1a0427c863114011a0618189f481cb248448f819880e301c407281968cff1ee408b82f0898b13142414033806e00ca300c601140919f624280d108f916865038a0103321684391815b093919ee4fa8589096e17a454784ae8cf3162c2c68a168bd317a44fa437795220dda33bc15902a6129233ac9f7033213541d3467393f225cc26f81e501d519c6185812d05e2187c2d2466d861625cc30c438b92ae0e2c503466b92e6137c3d9411d8912047427341e3940e078c0ee8395128e2802181c66b10da0c0c500466b90d2280a334c0e901be12fa262c14d0989164e2c98591142d1996502822f0cc70c2c16d461b9aca17f66be8d8f0bf901d630d849c80d701d403540f181e2042423a46438c860662330ce0d0aaa17d407dce1d1c02381a076c0fb01da11d232fce071c2d111e22381cc841f35dc6c58da083eb27ec2728a9f09cd032e0fa80cb041d19762c8831e8cb70abc02082008cb3349c69d4657985a197c6174071940601c415b828a82ef30b40bb8c2e8ca3365c1648d988c9f065c2b5864d80760522325cdf51c0d18fe13b82588c7b30b432b8c2e871f365c1c78d9881bb03740cb410786ee) (ReplayFast.packedGroup 6 0xc84206801f0d1d0e8e02183a288b7116c0cc4841920e243450b47bb81fe051a09ec13d13fd1d7e3dc8a8b0f7918fe3e7819888bf0ae46b6434b88220c9c22f8323069618fa2aeca091c02381c2ae466188be0d2a21dc43b087e285209ec9d102790e0e3dd8660863335741c183188deb0e0c3af45f598861eec37a45b1870635742d842079aba0e0c10342af87060aba22acd5d070611522a4c3830be914f61c1853c8a2f357428b420198861eec2a482008a67357429943599aba0d62131c7bb04c509063dd8c4304810d963dd8c4306c910763dd8c43083909f63dd8d5d188609f2214c7bb085110b63dd8c4308590a0e3dd8c43050509e63dd827881971eec065437b98860dea291cc430a45002e621800b189e319a191c38306450d2e1c1834a907335746b2483598863132410cc43189520466ae8d668e0f28143838a1506120b923f2c7e51402208412847e590c612f426045e390c6178a190c251060628040d287e5049904f64fe881114160f141e3845110520ea421f813d0a8227da09ec9fb0dbe0f141e3850f0912047449c83bd0ea20f2c1e6874b106204f419089f6827b28144fd81a5103204f44fb445b8e76116c2d248338a1e1b7c40c80d509810c8643186f913f2101c5048321014202bc3e0873b08b60ad2190ca050a1e1b7c190882505b60104315830902ea1a9a22dca8b0f7104f640d856f0ae220cc09e845a9033280436f846b103213ba419c56f0ae21eca408c3cb078a0ef41e3821113f218744084831927611ba417c87509aa180a416c87509b61eca3a8c1d30ea11146505843b08a210da334c66905b206640a984a6861f0f64187831e9053282c21b8a51086120962a083a50ac50b7e08e82de904705543fc482186061f9240eca090baa2404241481193f61b7c408481b8a1e1b7c5008541074a0b4c23588198086205618182488ea3139c27683a90ea1204e504836f07a6047c08a8482902313e44fb480f90ea19aa2f7c25d0fb217ba1b7c119024e0cda0d2ca0105ee0692041ca07141610ec21b808306dd13ee6218d5d0f76090428b880b04f9137607f84dd157e13ea357c94714020fc44a486ae901b137c07780ea899f27e426f897309d112b626784ac86231404122400986220022405c55b1a650e0e1c189fc8a43310c6268520889731e4225480793f61f043e382f10a121fe43ff480193a2282a3ffc2e9150a0b4a337c54113ed18560938614893706bc4fe4209940208240748ab709350fce04e89f707e615044fa43218cde11ac26080d506411fe6244832109cd1fde0888488820b03e4082469998d631dc34c47f59416110c21845f1941611743d044b3884a080c6268c6118ee3234650877b011619543768d1f048a1e9c2598c9d0e2a17c464447a194161e8421747f183d61bdc01282488fdf1b2c705435b929a0d6a3f6ca0711fe123a3f5c5130fd3144410647e5808613023f0ca0711fe1aca155c2ab146e0ab23efcc7f035a32023eec1af18a6320462e85fa8fb70c0c17247d58f7627dc5cc868704f11f4633087bb96da02745b747b198be31cc3a9443588ba10d23d7c6551a7d1eb650188630a1e0f5a1a9c443064a0d4c52884368f5311dc50247a78ed61db40ca47a3940e251c24747a194ea0eba3bcca0508ee1c5a3bbc7770ef213023cfc6210929120e19b8ab309051c1e17587068c4f0b0c42986268f3b351c1e48d488f3735542078d471a921d5469387cf0da21e661228c8919391e566a387198d1e35222d7c25f04ba09321b4c42b0b5d099e07c8368848b152412242078a92149463c8207191a14a4650852f04ce0d6432a85351a7e14fc6aa854f1ace1c6429e420d8a9208323bdc54904cd149e2a485268ee7152410342418a92090213ec54904f9029618680a48ed316fc1d246278c4e065a1f8c38b07e228023b1c61d0df213a23b0c1f303a91d7e7008a090522382c15785551bea14f46f883911c351d7621e844102e91c3e22081cc8a630c6c0fd868b1411013e156804f05490c666938d41081e14ac6b385311af614d46c7853f1b4a153c38183190a79023e049808f13f2137c387475b88f2274421b47598d2627ea333cc2d0cce30ba3abc62513f5045e4fc84df0df2045a3aacd470fb235223a9cc8b18a613f22aece171c320e446f8855c8cef384c70a89110ced1d4607f83688d8f1b1c501447d8a3e11f2363c6c705bd1d3e0db84888bfb280c41d85fc874327d41d08a830b4d152665581b71951080e2a482030e9a308a101c20318751d366168c2f1836293c60c46779c2619dc70a474b92d628222e2c5470b891d2623b86008e8f281c2e08727090f121c55e83948e87240450185970a160b7a39fc5950b36066239bc9f50a8227da39ac4db03291cbe50083db03be0922396ca0709ba2aac248472b8a9615340ca417582ea05c450a472984520ca2018ca0105de07ac01847199af6386c6c78e0b1b4a1c0c3654717940a0c2c3034715980e0f9c61b8c3902ee306414b471389420ddc388c2371401181e502821b0c0d1c3e4fc81e507111c366d08da308a6360c2ab45fd8e4a17f2383c2f51429181e17782e4874327d42858587074116c650182b91ade10ac6ab8d671af6363c6d287030d96382c70d8327064618fc1a5845f0822385c7038df506ae083c6b285af9aa209b435141cb932e)))) (q (q (ReplayFast.packedGroup 6 0x57a0c4cd3f13f6388c1f883ef0d6e06c42808245023a122469385b9081e34ec1cf881109fe14cc0afc8a308a904be4fd8a07133e27d428786df14020ba4260804301aa22d41f8824905de1c4c1cb815f116e0f4c09781890d2d22d64fd8a07133e22143f687f880bb282c2f88583030e0172457ca01043609742d7824f008627dc11b831c8d2302cc05080af0d2122b62df83ec8a9328046c18daf0a9220e41b4820d0a2231fc6408625035a1a342fc84551ada34ec38b8d328c7b31ac64487530c7a1b42455cc7f19021b440d781ad089d03760b880dc82f3384c70a890d02f2285a454c54113ed229e6a387d31a91229637b87f49147351c6a487550c7d1c063a0868a8c7b18f41bd43699a3e0da450041d183a2130220ec9f9183605dc20e46e993ea143c2c586e909a51a8e60389f9183605dc380455b9072156c35142c79a7621e215fcd971b320afc1638a14878f34cc22283c6829b056c0a648a18e06135c6d2489f99421dea44eca01007e21f244acc3710411d8e114876290f3354441c47eb83861cfa10bc8fd11f627dc37c84df04e203bc10b85968f7713543da476390fa281238cc25d04be0ac2380c29706f5198e3318a04845308a4502433f80ca0cfa0becd971b32213c16382bf02f91ade553893c8c6b251c4428aa712790b7616e8e148c4f10ac22a43199a7e14ac1ac8d1f1b06349c18c8d3b1b2e366422a88591a8e183669f852b06b2347c5008d831a4e0c6469d86510e3211522fccd830d1a1ac41dfcd550a6a204429f8d7b0a9e363c1df45b3821a05aa2d4c37b18bd166637c870089d30dec27e44d79b2e366432883f488bf1fac28b44598a22083428987950a2d0fd642c862683cb27e40f283f4879b354441c8d7687971c9c3d143c79a7611521dfc6cd0a790ab615682a903ee0efa1e2c7991a4d0e8e64e824486cb2e0c4fa89f717321a1c1b2424f849e28020fdc1fb03a9093e1288a2d049d0cd62a786cb05f317e429e42dd876e0ee40cb42b586360a920fcc4b708b107ce4428aa712d60fea0b1c2dd1409050e70986351c29042626b84e881cf35e46c5870d08be368206ec1b30285020e04189fc81af1cac0ca84db03f1020e50480e708120cd450283c70796031c4fa887905b627dc184812d0eca101c1fc89ff078a0ef43a5845d13f6020c18b866b04c2135406b80e7081228141e383cb018e27d443c82db13ee0cd43a5812d01060c5c26d82610eca1ef44ff83c5141227ec22e83bd079a06a428684ff06fe18ec06e89fb0eca1b7430885b281bb01544e888290b060ea40ea81f30ad60be4087837701ba02743a440dd82121adc35f850d13ee16a437d89cb0745035e15a854d038601544e88829085e160c228843f03aa06e40ba8a1503e6058c0d9818f0392035c06e43f7913218ea17cc4e709ca06dc3dd408393fe0f141e38879140a282407383350796031c4fa82db13f627dc184812d0eca101c1fc83bd079a1d2c18d81d507ee0f1443c89ff01ce281419a83c70796031c4fa82db13f60c6c0ea8309080e0ef41e6850d01060f141e3809b13a2160a041c74906520bf417d82f913a227ec414858301060ea401b81750d4a16621fbc2b5012e153408285cd06520bec49b874113f62744414858308a20ea40cd8037142a05d435281b3023a052428383f68b6706542db875b0752040a2a6c54d140d0f3e2d985d10f3d04160c28104861f0f3c187454d933e179a1fbc1950ba2183219aca05018e27d41e581a481cf27fc4fc861d1412031c4fa83bd07960f1c3a582db0cca04b44fb84df022e1be43b180e70a9615341fb40e7825a09c407780e7112a04b419a4895833221841584893933a22464cc8a16911b065428fc51f0d5919ce3938947133e0e5223ec9f713f219cc26f887508f9221e39580ee9107144c28b48818e361aaa15ac409056a135417f87d905e20ac215ac199056a1cec158887f8f9e1d7a43eca0105ee092243dc725118d21e650589d113fd21be1cf882c8abb0d4c505441993f6267c20c449b98fe126c640434b9c0237dc2ae8e07069521b66a385d91a9112d625a88698b1213ba1a5ce1d0695218639d87cf0f69215639383d69063269450b432188ba068a063c0c71409074606a82e88283143c09ec99f03a1031e06389ff0a8227da063c0c713fd03261818328818f031c30e89fb0dbe13e44fb40c793f604f4503850f133e1b7c24485c113f203fc1de885507960f341e3883106520c0c4fb832108d6032406381408bc715044fb413b8e3e04ea2b2c50f0bc5123625e88630e4e1232282c5050a3e159242dc49b032d0e8e2ec831f04a209341d18a0090ab215409e8a0713f20ef41e583cd13f6267c287809d13fe1b7c418848901fe170442684d3064227da42ac9fb13fe187436f84f913ed0c8608e8409077a0f2c50489fb0e9616242c383a50ae215bc2f3873b06421ed2426c0b7109921464e889fe909f19440cb82c39b2e0b0c6cc4675814219d2426c0b5028121160d4856a8d63365c6cc86510d620e3a3f6ca070e4a1fb2363c5fd0d8d1a5638f8396829b05343af44d3908a1ffc50044d1874a1a54269847f952e11fa0e7c4d103fa073c0ca4673873e19ca425cc7f191121261d282e8908f034407384e8908b13bc02188148ce727e426f887501de19ca40ac7ff102a0ba2190ca01023a) (ReplayFast.packedGroup 6 0xfdc2228d33180e1a7c1018521106a314c6308525192a1dcc6d78e47139e272c0e68df11c02360c71186b70052021c184846d0e2a208462e844b19421dec142852f000e301c34f82030a4220d463085250ee611b438a882118ba112c650877b050a14bc27f8c6b0ce231cc04b862519120d9c64e82450dda34fc6aa88110a66115469d8d271a523474106878d0a22186417d40078632025405786d118d631cc6448c9d048a1bb469f8d55102214cc033878d0f8634746938d3b08aa0dc4003817880cf34cc603869f0406148441a8c610a4a1dcc2368715104231742258ca10ef60a142978c731912327412286ed1a7e35544088533061204b435b83f11c461d7c30c82ff0d46136c27e81950a2208346948d3b08aa38540c4837111a600ec0b981b3027d00a63b286b7141227445538635140e17c40c281870502041c1fb84451a66301c34f82030a4220d4630852508ba32543b98daf1c8e37c47008d831c460b6c3448d1d0a5214bc0f282db0a0e1ab427f807d00ce0a94154831b00c61d7c2e681930f8e1dfc3e4878505e2130c170802f006e00a425381c305920fd4327856b017a016a0f2c1e5014e0254057838f0da211b4635871518ee20846468c5d194231cc3bd8c890caa327469f82451aaa349c4088d3b0a66354429a88390a7e35f46c78da50e061bd41ab8da11b1635dc6b6844305c20ad43ad41e59a661114603869f0406148441a8c610a4a1dcc294852f0d6e18d46f88a071b06388c0f2875f0636013c152846d03221c546358c7f1042317434c8c73194232243bd8c9d0caa091469f8d271aaa34ec40885330cee11521dbc6f103790e26286885906ed0cfe36c811c827f1e7c07f813e863304b433881e5079e1cd417f42fb8d4613f215ac32b0b9907963c582f1079e035a083c3f70c6a281c2f8818708ba27e437c84df062a0e24083811709fe19c44fc84df0df21ab427f807d0569041e0f280d7020e0fdc4fc86f909be0c54395811703ca035c0cd84ad0f261e2c3c886f708b620a428682fa820f066c35b86f70672237c414875f0cfe0ea43c38781020d0bee1d48443072d0ad615a867e850318e4331425386361d7a0e6c3e9087e0bec0da81cc842f00fc1f582f70d12094a0dfc6831409069e0428a0913f627d4431850f13fe1b7c0d38899113607c423584c109620dfc24081bd0ada27da0d3c9ff034e27d42a089f6834f27fc04281a70d0628120d3c9fb13ea1b7c64a874b18d606f44fb8c5317061f4438a882118ba31cc4fa89fb0dbe143c43184c1096e301c34f82030a4220d463085250896149c650877b050a38045048d831c461a1c2eb83670df227e460d86a3173205dc3a9842d13a232741068e471b5e091469486ed081e3504408852b0a661d9431a86b71be21e2c3cb81a6837b2a9c23741ad93a2282a0d3cd1d1a92189a0c4ce131c2a0d9c1dc83b70815057e002873e810b02144e889fe829f1cec43f412f98fe0ffc64040a998fe32040d6885a813f2e0c4fa8c0713ee2e6434385f4810b27f45008a0b140a027c04283eb113a089c110847900b902165008a05013e0bdc01f8a0b13fe27f422e8e4718d6347c7008a09180e1a7c1018521106a314c630852513f61d2c7118a071bde22141c889cb139e11e45cc846d0e2a208434c8c5d0a4e31cc294814f0452086c11382210d6e34cc2c183f1048e020402b84c30b9a04bc64a805900a62e1465086af0ef602a432a8bab1a7e17d4042414f9a3e301c34f82030a4220d463085250a4e14a450082f708da1c544108c5d18e627dc6d78a09140e0e444cf88851bde38046c18e23113a0f94172866302c60fc41f7812d010e0c246998c95013a1fb40d88ca119121dec64e8655048a34fc693852b0f3634ec18c881109fa14cc351845509be1be410b875501de028a082c1210209021629584fd0ea60c6202bc74b1412281c44282290d6e0fc450589fd08ba021c1848415082e106c14081bf067e01640c2805300ae0ebc3578145036606d450a8085034e053c0de412f8b9a0164029884c8147167c1f6409f941628144ff89fd1c8e31ac68f8a01180e1a7c1018521106a314c630852513f61d2c4fa86df0a1e1f4438a88210d32149c2948479115204bc1f585f1115e32540c381851a663284344877b0caa057c11b80c9049e0b941248081010e00e420a809f0146106a0afc9f513f6143c50083eb08f222a436f84d31b5e314c5c187d10e2a208462e8c731c0228246038e23098220cc0218249049a0bbc6b68823133e37c44fb8b9905821a1c1b3860d0bea09143a98c9c825f28044fa8a05141611e468f8c070d3e080c290883518a631842928b830fa21c5441086990a4e14a46358c5d18e627ec4fe8e471c0228247118a071bde0e44097821b1a6627dc5cc86870bea13f43a98ca30ef6195469f852b192a0c62097ca09140e0e444fd899f110a37bc50089ff13ea28145058479115236bc4e78d1f180e1a7c1018521106a314c630852517061f4438a88210d32149c2948c6b18ba31cc28786df1c8e27f47008d830e96388c097885d046e093c172808104ba27dc5cc8087061234cc34385f509fa1d4c651877b0caa34fc295818909a61ba42c48587116a057c34b43199a3e32743cd82451022349c299854882bf0eec28082451a4e0c642078d3b1ada204440185330dfe)) (q (ReplayFast.packedGroup 6 0xfdc43189fb03fe12c404789f50a0a27da047c195011e273c07c41119082385207cc9f510c6143c0ff846b096e1e4416c8817133219e44fb408f94121744241811f0f3d015e504848302220fb2014c007011e00a402b8a05140228244428a0707d600fc43e8719112e282c44d85ad0e9627f40828689033a0dfc17189f680af00a45008a09112e282c4fd8885140e0fac44c889b13fe001c3a589f50dbe07c4287805701f2272c4e7847913fa225c5058885140e2814500813d01020dea09eca0113f627d428786df110a281c1f58899113607c43a28819034e0f4c4fb40f984be0e5a02bca09113627ec19f839e805300a40d689fe805328044ff80070e9600a404e80f9007e0ddc4e88479140a0bdc4fd80571402281417b822902c5015e35b83f110fa091c113822113fa27dc02b805d140d04a63ec819881f327fc4fa80290a8227da048c13d13f500a607c800713fe27ec5008129140a0bdc1bb803f011e1d2c63580290d6e0fc443e824708f227dc00389ff140a088411389fd13a2015c02e8a06810306140c3868880af1d2c50487450a3e20b4040822113fa274401f8091032a067c34485cd030e095c22e842f06f6015a014cd1f180e1a7c1018521106a08144108c630a4a314c62e844b0a4e14a464a8ca10ef619546998d3f0a5627ec639879b102214cc5048a01007e306c3b183f107d6281c4cf87ed1396273c23c802913f6267c28786df091216e41cf851f13ed00a65c283830d461ec427e8c9d048a349c4fb8daf141227447238d330e8a05dc2298e2310ea0ad45cc8def1a3e144410683690a2620e40148d7d046d0ad663f8c810da20ffc3dd42379af214dc6c882b4825327ec3a589ff074e28040948a07046e281400389d11396273c23c83f5044e088402e89fc87eb27d436f850f1412280450383eb0e8a20640d389f707a727d4287875f0dd2053c2c485d913321fe21d3c00713fe08dc09489fb0e9628243a289f50452280450383eb0a1e1b7c40c81a7067e0e7c1e789f710ea0e943e787b50ade06f219fc51f13ed04a64fd89ff000e27d43a583a702521ada0e7ce47067d04a650487450dbe267c28788130122139c24488b3116e16e426c89af134a0f4c0ca81cf05b2205c42e8697025206f21e9c51f13ed0e9e00389ff13ea267c36f850f091216e41cf851f13ed0b76091812103250976216820c846f27fc0038a0913f628044fa8a0504be097412782ef046e07fc28786df08d60e5c06a83f107d6281c4cf86c70e8622b20d3c3a713e905e637386db068d057616e8e1282a3241c70a4147822216fc25140f993f628245008147007e27fc30e874b140a0bdc23c8377000e1d14047815102ba274407c8a01141200fc3b183eb140e11940d389f681f324f41f8887d048e17bc07c83f1048e1a943538a09103a267c081817881f303e45034377940200fc3a585af04be09741f8824f07561ada07cca0113fa051407c8689030e11743d0414793fe27ec4fa861d0dbe13e44fb408f93fe0ddc4fc8a09000e0f4c0478229028e27da1bbc9d11415023e047809d14020ddc50282f708f2058a047c9ff1412001c3a583d3011d05e631f817887a728041bb8a0508f2086c33143a78fca09321cbc9f504ba1f942d7431199120c421c4cc6b0f610dee22e87a086ef27fc4fc861d13ea27ec36f84f913ed023e4fc89f7066a1be4047433f9b223694381827f0be20a020bcc2d90b2e05e40cc41a78a3e069a19ac9f913ee1be423e431993ee0284268408f8bb6023a0ffc1ff13e90bee50389470e4e0e5217cc44310510b8e3a2886e85a327dc1d2847f074d0b2629a8d8f056b14fc6d282a58e060a067008a09140e37bc1c8833484fb153c17c42078f4e22040ca41e58dee20a20eac2d909c5070e1bd84cc837f314c21641a7873e051a0c8c885140d05e639e8725098d051e3a2880e827f051c5148144820f081441040d78e2a2082066cd53107102f610d8662810f22e445886b6810b27e460d817709f501f650282ef05c5019e1bd80050fba060a031cbad17561fac06d40299a3e280428b827d1a8e35245d68bab0de61654347400793fe06b44fb89fd08ba28140d381bf0e96282404289ff0eca18d450381cd1be23804603869f0406148441a8c5318c214944fd8d831c4627444e58aa7139e391c2f88daf030a061c64a8773050234cc22283f7020e001c2d6889b06721144414872b1ada0ea4014812d010e0c240ba846d0e2a208462e844b19421dec142852f06b2018c603869f040620d46298c6108da1c544108c5d089632843bd89fb0a0e13fc635867118e6025c312811d19120d9c0db8c9d048a1bb469f84551a76349c6948d1d041a00fc288814909fa0574351406386fe035c0cd84db095a01040c987b30f6e0c6c464873b0f8a1e3c3c3878103aa38543688d1d072e0b4416b8207019a10cc0db83b680530ce46b683f711361cac2228d33180e1a7c1018521106a314c63085250ee636bc3b286351be227ec6c18e2305b61a2468e85290a5e0d6401489fb0a0e1ab427f837700fa0a94154831b10ae1d7c18f833f05e100a61bf819b09b612b40c9838300c61c5415582a51042064462e8c6b18fe31cc0148c43096500a66448d3f193a09146938d3b08aa0e241b340078e9627ec504876513a22a9c31a8a070be206140c38281020e) (q (ReplayFast.packedGroup 6 0x28023bdca0b08ee091207ec0fd02de04fa3b9c0af014e118c4fb450b8a82142c4318587021712ec372856281e7042c0798474847f08fc61682030d3e301c5268c2e84770ddc4dd42399402010c11c404193ea010411d46ad940e1a9c1ca899f13f51a3e40c89f48903120450345c5902a27d2141c2830d590b8e04b868e8427084c4fa408981120b8a241c0890b8910ce21989fe84230874108419187c20642182c30509050fa63f18880836b06d41f4447588ea27da302c2310c09147e3f3851e87370bf41cd476d94020bbc2bf4183803a00640c146cf8046007c0c140f181de03c436784e68967347c3c68d1c855700fc2bd42138b1612ca032c313055500be032802f042509ae500803d04d5105620a8a0084d709ac2d547678b2e124a3b1c1dd0b991d564a4832e83af075c3b0447b874a11ea0e2c84310e207123a9c561046d1d3e19285e48e9702bc3a4473983da0a1a23dc81f104e11ea128c739062e1ed43e782508e9327dc1d281990a3211ea3a3ca0305e601b414347438cf60662245ca85091517163b681fd0b890b8e4b582e283030f840c0473f8b5a0c943a5865a8e6b251c01f8a008e131c240c947198b3e27fa38ace1b1c161b2c38187138572369220cc41913f51c4650181dd05191c3e1d48991105112be27782d3095e01cc17e8286854f0c6c3a282a68e1711dc50246ad8d5a0e8a14ac073052a12220d3c2b1034d099e1338a068c9b27e409284090c991bfe081861503310fa618283e88dd3077410f81fa8dcf10944fc8c1b184617ca363c12d09851abe432871087970f2c50346ad8fa21094611889507111aae70d86a5884619a21e3cd330dda0f1a347c0a1096e2092345cc6b04b904460888e128d0321d428c88368cf30c3418481748cef34742804669864e19842cf825885fb0bf4340465d940a173417983288c9f1d944b584468c7f18fc502464d82e6011c0b344478e8a21d43d943e987d2111a306c60d140d191e4fa8863097612fa03ac71b00e900a6165802882c3082c0b04641940e1c943f045bd940e252444285bc8c7f173419444198a0e10622deca070b7a24041f6463d8376002230cc619140918e6321864088ff222423f46198c322744505462f8de2090a30cc9f70c320c9450389490b3e19944fa8619045e28243728355013a091c1928a0706160b9418183a10b5a0cbc4cf89fa8c1b267c3064627858204b41724619845e167c204861913f619941aa809d0bba28041ed812507a918662cf8a070cca27d437289fb0c23143c20c432f940e165c24887ed065d183650389550e8d11d623d8a9d08e917ee165888c80eb01d45004161821a18bc0b045f382ee22522f7c6471c2516be50385bd1202124a22bca0508ee018419e85ae8013115c0044387870e13822edc99f0901176662e85b58bf60e8a108c3e1042105460a88e128b5f173417345a58f8e187a2cfc47913a2282a2cac6f7140d06461f883eb03221ada20dc65508350f1e69f83c68acb251c3b286b68a9327d425b8589095d0f1e6c183c683ff27d42a381fe88fb37bc6c18d8f0a7611f2299c70308a63692293c01b0a4d14a655d87ac8a4f006400e864e810735541e940078106001a290c4451a3d0f1e5008d1d088a349c6aa83d3078d05260a486a70e9d144e40d89f48a23196422a4505845a07ea280cd33088a220a27fc38f1b41138e6bb8d9088b727d418e84b708b5137628789f4892b12544fd44d38752264c414417d909e05f4326437590ea0dd2268c74510ea1a2a266c2f108b50c6604b8318896b0bc42d284d505fd12ce36d82e8839726940e544b18dda34fa256c5910331125628786df0239120e0da870e854b14fc1524481832a16742dc839488ff1c7c35541a5940208940d242778b6a125212cc27704b111f629f855f0549019e033884a88db211c0cc4463975a1cfc5d541ff93ea218c25881fe828327ec36f8140886b223c09d44338dbe13e2216c0cb052d106e69f84179aaa0e5a071cbad01c62eaa066c879019a1d5428986d10fd1105668e840a881f36446d2440b8856111443c406798d627f431e80670ea50d56502830b06a90f3e44d83ce850b149c14243f58ee60a121ecc5270a510c8e3b9852884ef0c8c13b43d3902214ca1d3c8111af90e5e4088d7a847f08fc41a4203840620d21c1cca30ef50dee61c882086ef118c4fe43698fe228021a9c80713e90cfe3348a0285f3229450542b585f2282a07cc0f91409088e1118a04817b02f4502425f8eca1d8a123c4b513e904ee3f1813a848b0d4c505423d886a282a11bc7491409083605386fe820b0cb408241cd88e207320dec1bd13fd08262b28a02840f137450342058ffe27d20f8c4831411035606a820883b307643b041bf8ece18420cec70b13ed057607f823c81cf039c107411f837e0832047ca050cc608c408f402986fe081a003c9fb000e282401489ff0e96023c4e589cf02ba27da0afc6f705f105761fb87450eca21d43af882d0a3e05743d987c706fe0f3c41782d90a3214341ec88370956269432e415d905a2232047ca05011e097c3418662827b000c0ae40db975a2eac0af80da823f08b402e40f985e617ca047c9ff13ea023c2a089f6811f001c4ff8029141227d4431808f13f607fc258837f0a0a27da047c0290e961d944ff86b71282252c0038a0913ea) (ReplayFast.packedGroup 6 0x1c9c4cf852904111236291848c8ccf17d430b85250d32199a0bcc17913e909de13b89f486fb0df450042638936098a1cbcd57072d0e9e6ab83a687a7355c1e945179aaa0e9a120c2410a2d14ae376852a8d931bb46a046558caa14aa1c1cc8b07050e8e64583a2847f08fc63046a9847e318a005c23f0015080e1018c608c2f080c63145f58406002a27ec5f509f90f9e3e883e6884b1f4421240cb81960f9a078c9550f0d03b607680f081ab03544fa45c5802a1ba2296c52d1409137610e85c4843f087c26e46118c2227ea307c45d10010bb639d82ec893f217c24f45eb8d52280a2e8c5eb13f111ce119872e859f0b3c5054413882611ca241c9470fc108662e889f483f708640fd447f93a2282a1f4c9d113fd062e445818a81171dac1f4408981160222046c08d0905113e3f1847e86f3025c36440d7940a27dc30b870b089e347c4fe87bb0dce035c30481bf0dba1be417b859f14160de42a589730c1e167c318460f8c1e281c0b180810be11eee5cc80ca8c2f2e6406589f7013a185c37380d70dba1faa30bcb99019610941018c950c2e318c1fa889f0d31046607781188f0f17042cb8727133e231a385c9d113fd1236292848c8ccf227c1fa448d891a0fd21fdc97307f5113e22782030fa2109224dc0cb0849113e64a870b0645060e24d81830cce113a385c00b0a4a314c63046178016318c292431593f2185c4fc86f90629150e17e85428cef19dc50045a39a6634ec2ad449f8f86168c24f46bd863e285c4b187bc8d470f3c0ca45758e1619922b9c5750ae61eca11bca05046e171c40b42b394060acc35e42ab82ea0aaa314ca070dfa16e44688490855703fc09f41b7836e03fc31482aa8b8716b444b86b2889727fc2e184328713306c11f800b020e318c29287d10d46317c225889f050a14bc1e98d551a7e1bb41c483a28d53267c42a46a783da1c9c0d2463b9b06083a25fc7570f7512de6b78a030ab21e1a09dc9fb0d4e1aa209cc889027604e431d40d381a61eca06aca01096e035425f455b8ab621e2187c9cf13960c3a1b0ca01027e0d840a2481b941611dc21b46e193f6139424486e1061d0eb61958280869f0d3c47c4013802e003c0098a0b073a1aea0ddc419075900260dd8008903322141fe4817846615842e6806d00d1138647d84e0902b1c740ca48079bde37d42cf82ae8f13089423b83d48efb1df43c487b68f531d045044759886627ea1bbc377135210ba364c0b30eb11aae0f98a088d031b2c355446793f23064233880e891b1a6444f4361891a27d21aec35d06c221f231cc83f0d0116662cc89f88bd70494364400988260022080c10113f115264fa8a0710c61c9c2d385490bd606622eac5d50166029c4ba86388a5b0bcc31f452b8a5614b44058d3e89e713cc4fb463d8f52205204fc9fb1732032c06b863d013e1a8c4ff89f7180e18744fe85d90eae1f7c21980db100d20560968810852f1f4414b46038eca180a1dfc6550a5e34fc1ac83be8e47281c39188ff092517666358c53192a1762033c0670745204e38e8492902328142b082da901f308c44a4807970a17d2401ca050d121ffe17b863e8fe3325444f44938926281a31ec389192a0e8a1a1ce1307220d0c50342cf88ee0b3a12dc25b049511ce239863c890f121c503472f94020bdc39742bf89be21dc4bd831682fb0afc0d9817c8fd727fc37c83788d77282c23b8581059d1ad62158050824f281c2df81270d761ad434b84908f6331dc64642a9922a246c50b40cd9a66111416340518f620332026c04d00a20aa231cc6090c7111b6117846c8ceb025433a45638a1e158a33ac0970ce91f9e1d285d08fcb08bc35047a78d2e1da23bbc61b0a910406080816f02d11d9e3b284b48d670b3c505467d80e61412247c12d0fb5081e10386b3091e0fc42bd45d18dbe1422256c9d11415034e06987bc84ef281c4a38885095a140c3d3418b8ba209da0bcc179068e062c2d3446d8452086c23644ad940e08143bb85890b0e1d9a242c9f7140e1fb424785eb068e1bc433e84ad09091f861f887350491124e2478aa309251f762e0862c86331be418c447b93ee1cf423d47c78922265c50b4769940e267c3f6876907d91f165018a0103d629d41b4804b80960a1a257c589096e12ba3ddc7df01b5113e3ef844f0da1142628482048ec32804180803f089117161ed840907a914163bf85c483c3078428246a186161a82382c70513f5168618582e483b7076c3b0446d8c6a280220cc9fb0dba1062137c7c904de280208cc11708d9045608a811886fb168450340719406110c038411982320df2138c0ef04e203a40cc47b1901621e23c8cd3b0dd721e43c88d488007126c00146ab9c16154435544dd8dee064c0fdc1df03f50ac615884dd034d191e4fa85dd0dd6143c54d864680071b444fe80030fbe065a3d6ca07110a1b4a255c50d09550fa644c83e882d327e40b48a2f02d5075616581d48e6f0274502816305e61cda3cdc3f9080e285203dc07b032518de3e386368ea71d4c5024797940e17044a481568e2b1b3c34642a59bde364429d8713054914f66bb8d910a7614fc2a787150a791e4e10d86d48f2321e406687cf1a8d1e3e1ab87878572368221ac76f08690c564fc84df12ea0c523c2c5030409122e500848b09391e062a089f68eff0b4c10280438086))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac08786d1093e1fa469485a31a760e9c29b853f034219dc6bc8d911b4a1c0c365812112d6226c4e5830f0d7a285c18d894109161adc0f681250ac20f74384884d006504860ae85c903820db425181210a3e10bc1ab8df5055e388c092832510220f7409f84510cf104864b58029032a08ec1fb813481732744505403588fe274436f89f7153a15bc50284d513fa00d44cf860f141222145cc86331836126c611806518d615dc2bc86f10df6143c62986110282074c244849518ba301c07f8c7302ee10b427481470c66306c0058b990936308c03286a90a4a1b9c68f83d907061954603842d02ee391c5028a0113fa15bc54e8daf017a34cc64a84db0f5e03ac69383d30f2234ec1d3805f0242147c05c8e2308f9048650282f7032a05fc0008121000a18fa0bfc96b1c8e36bc1cf81950322113c42680c91c4611f20a3c2e909de217443380bb04720d1c26481c1028e25ac0bf8a010be2172c1f580810d1d05fe0e4896b068e221438f8741090a23e40bf86968393065419987f3090a1a5c0bf84eb069d06be36f830f03a506ae05c81f28343041450283eb05aa0b9c05b857a8173049406480b70d71017e500803f05ee17c42e583eb0102092201ac1ab1be2281c3198c1b001627dc5cc849b1846019435485250dce347c1ec8a0118d627f42b78687153a1bc437d8a090a1e36bc502820b0dbe098426a805f17060ba4277877f0606217443380bb02220fa472385f1192a061c3f880810caa0b941858d3312d61ebc01a8d1f13ee2e6424d86331836308c03286e7140e28144fe820b14121bec3788a9d0ade1b7c500850f00161aa429283d900be0ba41f485f10fe20c0c04082e5061634cc3d78c6b18a631746398655192a391c433885d02221a1c5c184291be236bc2da8d2707a634ec05c89990ffa0c84269886d1b32105c1928e0110f214dc71184e28173143c4fb8a9d0dbe15bc1058b990c66306c24d8c2300ca1b9c00586a90a4a347c1ec805f09de18ac2444035980e027c0bb83eb08920d9408f8d270d1e35b43c8842b07a6077c1d08d7705ba3644234853b006a2664269886d064a380471182ec806b08e4265841f09920d045008a0707d627f424484e7092a02e412a81a1006a226c0d481af03321b140bf84c48357274450541a18472057420f84ca80bf27f422e8a051be2281c68f8a010a1e36bc36f80bd05ee34cc4e88e470be2061c0c287f10102200c32a87af05ca058c008832b0802077c184830d016e02ac05a85951c02114441482b5053e0a84239887d09ce12546b68e2307c60d441ac81ab1c2606840e4805f0bf10e8636483a08e9b063c0e4456398a617b42da42bb90c6158a0a8ce131c2a0544377890d0eed032606482bb1405032650282250c62032423546a58a9e1a92312cc5309d116d607581830f3114f65018d6f0a790f167238d1f1bde280c15c8d6f13fa31ac373889f18a619543d78c5d06b231cc29a853f05021c0c6d28d8f0b6a0e8431283c48db71eac6a48d3308350cb636486da84cf0cb413340cf819e0b4a147ca0303d6110c14746fd91161bf2397ca0303d6110c1434595933e165426943b187c20bbc1d8418183022802328c4fd0fd2347c50088830e2a13ea03bc9f517061a1c131406d9b2e3664328807710b2214c036445f8006117a366c4770ab91a9636686a48e1731cc07546e39b1e14dc6d2853f0e061a0236dcd1d140210ac20583970a7903f61ee80fc8b1f1b7c3c2405b8b1e03844fa404782e6011c02d45638dbe158a342c4431051138e27182ec8c3f1b740df87050329137619284dc8bbf27444ff45678fce27d2299cd29085514a6502822505ee281423b863e89cb27d427384890bbe081225ec6850ce104664fb84df023213ca233c3e10f1110be6c180e687ff1e7437143fd940208943b043d381060dec1e943b78a821b6c1db43e7836e119c60343c9983214a21d0c417072e0dee4058d3a864335b44028d6e85db14fc22a827d1b0614cc365420793ea15041d04043897a010a0dbc3e7112a0dec3a6829681d7314c07540ed93ee1be426f80ec81d70e8c63584e881730fac0a4406d80061162035c005141101163d0842f140e16b41fe400593fe0bdc114800513f2086c34182210b9a130c096861d12d6020422e83b313ee137c37c80ed01d5001634182210102173434480690452089434482d5140e25ac4ff8191110a1adc0db8081043627ec17b8229044a088434485cd05aa281c4b589ff008a01b450183ff0642267c01f888500d611744fb81a30ace130c3af8693079204b400288ff0e4a0bb40cb856b040e098405c43af875226441d740b98172016a190c73b0d260c821ffc96b110a1adc4a280a10986273c22e861f07fe068a0dbc9fb00e601b40e98a03036e267c27242d593fe0bdc04082210b9a1c2c16a89d10be11c2e2cf84c28ddb280c0f584430e8d1ba60cc859710f507de4fb8b990d0e10a2032c17711290076185801d03ee019203ec30b043601f2361c17709d11296501899f094910de21b89fb07521704361446188c2190a373c6170d311b3e6f785591b4e1c3438186cb06ae201a2dacd1f1402105c1cb868d1a761b3c3ef8d270b5216d2065c0cb112a0dec3a6842c8a53126c611837b08ce301c21642098412280a06bc0d70a52109430b452981ae3254629848c8413) (ReplayFast.packedGroup 6 0x301c5d686dd0ade06f207bcc530b5200d207aca05110a280401f8301034a08941fe818103da077422b828f06ee1c3c07a811b01fe03dc1ca840d125e17da061ca0514021eac303821b0322096a034ca0900d207ca060ca030fea110c17c834d0e8d01a64fe82b304c228144fa805500d227442f8406993ea28144cf8a090c1a0b1c2d6833b067a0e742e6806905f60f441e080ff02c6030c060857a858f177c16742bb8b3a03c2159c2b31409055e36e89550b82055a159c9fd13ea280c15989d1059d0ace19d833d102e1972154c6dd0c261f72064c4350191055e39681570dfd0a7e092846680ab08d402a428f80d618fa145c28b0a8227da145c0310dbe06f212ac39d0ac2015211dce131c2a08ec1b34249838603aa11dc90f1222159a11cc7e5140908ae6118064843302bc2b341fd812e029c2e940c598d6031208dca090e8a25ac26c811b045507960bb85a883c3049426e41d389361b9c0bb8130839f1b9c333889f077d07265038a0912d631ac71186b71292301c21680eb09d2349c1e98d3b0f220e9c23e41c1940e22143aa41af822a040c0cc41ab887a1e6a00bc01706561712098c5a90261068611784770e9d06360c6883082730e2c1ee817f0272281a0c5ce131c2a17bc48e861a830721e41d3417f940e1c9c2ed416b89260ea439c41659416110c0f2415d8f4a1b6a0a3c2210b0904d630989d1026708a40408044826331ac6398625070504863cc818301d5043e635856313f9033e68f80ce8217349c1d040d1879e17ea067c0cf0f22195c27440cf9a3e280469d879110f21c5427440c989b617ea062c5a90e1500d66398034817f0344067403589d200d2018c59f0061021e0438488816f10d42fd40ab8a3e00a2038c89d0d1d00ce1e78198806327dc3198033140628144fe89d1006201c44a3856f153a082c13084d509b6029405f8a0903e6221405582190b1e165c05b40bf940a280c4fe80a5128e28240f988850e4602ac10c858f0b2e0664249818b102902de40981fc815728140098125141608dc05b8099013602ac408839d06120c3435988290eba110421e816b02ca1d343cd40a58ef61aaa038c261041618cc0198a03006227dc54e856f140e03240bb8c071be22e6424d8c1b184601943738c6b13fa1a1c5028d6f1b5e1b7c26a89d11416391c3bd85f1088632545048e011c46061c04f87f11052199c295832b06b20b74234807117060864102811f06ce01cc694869b065901c65018443140a0bcc0e682b300e215f4293803b02ca031405b80bf03660a2c170838d014903264a6861313fa0fa4505845d08861cfc3ad40b99a660b1a021c32b03c100c6019863304c227dc2b7857909aa2e64021803107d2282c4fb8c6b173218cc60d849b184601940198a03140a27f450087170af2010c1f48c5318ba31cc723861300161aa42928d1f0dce0f6426a856f0de21bec69982ef1ade36bc105826108ba28244b58885072202e46f7810f02ee37bc1c8888518d6306c24d8c2300ca280c50289fd14021c5c1f48c5318ba31cc72389490b82002c35485251a3e1b9c1ec86871a6622a415c8d6f1b5e0494064801308d2380464a889f139624e432a80bb06b21b443cc8d27074234ec29b853f0a9e042c43c8d771b221c4c38186cb1c16386c33484111c2e381c6fa8357096e220c3f484e908522e0c3b181a4821f388c40c82290f4a352464a852f113e0d643d78417021e04c40998123049207b40ee87ad0b020eca087c9fd1a3e380429e88791a76349c3cc88ab0da205cc2d986908063043c63581771836126c6118065180e10b42d48c7300161aa42928d1f0dce0f644fe8a0314021c5c6998a0505de22a415c8d6f1b5e082c36f845d13a2391c62984e9070619541ac8a091c020e4401887df08d20c440928d27192a388c1d08791006a14dc6bb8def039e07ac39783eb00be020433e4031872231ac2168a03140a27f462984e91c8e1bc437d8a010e2e34cc68f8daf00620e442168a03140a314c2748e4714021c5c69982ef1a3e0ae46b78daf0d9a08946f78c9501d6349c1d087910a6e35dc29f8d910e26153c38186cb1c16386c33484111c2e381c6fa83570c7612dc50083e1110a34cc68f89cb125a24e42fb83c311561fa4441868d0b7e042a018ce230242280c50082ef051e17c41f58313010200c2090cdef192a00d2087c9d1141500d66b780eb0069042e453868d10da0aa44cb8490817722144b580b3015e1e5c39d8997080902e650082ef08861dec2f888291032061c040834906d21ca2021c9fd0066010c5008a0707d6281450182ef0886274411e882901021f14111404393a2282a01acd2707421e4429e40338c66306c00586df0a1e28244fb86fb0de22a742b785790aee2e64635849b1846019435486e70a4a00d443182bb040a042c05d8043180e05dc21685a918e600cc36f850f133e122407f8727128e218c08582050eca06ac0d7849c806705dc6358c5309d20e0c14280b918d605dc62984e91be2281c28788630dbe0b8c4fe8daf04c204143b28c9501d614ac4e88e47011e17c46998187088a12c40418033133a2664269831f064a0cac70085f71c46200c1e386ef09ea0442019c9fd140e023c4b58a050be2061c6998e47192a1d940e681051be2143c43186df05c636bc24484e7092a03fc1c78767015e)) (q (ReplayFast.packedGroup 6 0x14fc6d2854f0e061b2c7058e1b13a2391c33484111c2e381c6fa83571b42362c6bb88790dd6228c3b9841c80ab280c0ee83b1028e06ec43e400180ae27f464a842518a6080c0bb89f709be306c61188950d32227c24689f501ee06145048b9901b614ac50280050b9a0bdc6d7896b1a66221471181f300aa109402b89fd18a6080c64a817713ee137c60d8c23112a123434c889f141207cc68f86551a661ebc4fa8a05030a03dc2e6800117320bdc00284db09aa36bc442899f00be1d144e880b70a3e114c2dc8621079e1bf463580db1a4e34ec1e98069074e14dc0378d6d03ba1d84241862909021ba43fd863880df391c4cf81f31a3e388c4fa803f18a635dc6c88da50e0609fc1d6882906ba0b3436786d1035e067c064405f884a015c4fe8c53040632540bb89f709be306c6118895091a1a6444f8a0903e6347c32a8d330f5e388c4fa8a05030a03dc2e6800505b60bdc6d7896b110a0e446c1830d0612017c6b6813503ba1d84700848307ca37bc35b81b10f4a352404189d11c8e115469d8d270bb1017e6c1899f084a015c4fe8c53040632540bb89f709be306c6118895091a1a6444f8a0903e6347c32a8e2313ea06145cc8a05000a13546d78a5112d634cc442839106b22a9c4e88e4700be01bc0ae8d8f0a7602b436e85c102060702056cdaf084a314c1018c95184622542468699113e19541ac8d830f5e027c6938d3b01d501be6f78b85084a314c10181771836308c44a848d0d32227c0f98d1f0caa0d644cf8e2313ea0bdc01f8d3303222064037889d0496301c04f81ed029e349c085820d0da2018c6c7841d0d1614ec35a853f1aee1b3c635865080ab347c5018d6f1a4e07743b08359021634ec24186b70f4a352443c89d11aee391c152403b940234744a381f30eca11143d786550ac20954041870f05b602b40c289f5140207cc0c382550e1e1d9401d89cf016e17dc2dc83cf03660bc201dca0103e627d435380550b0200040c2818704aa1c3c64a8b85084a314c10181771836308c44a8699113e34cc68e87af091a195422280830ac2251c44283911b060c341848b9901fe28040f981250eca251c44281cd07ba076c1ea83f913a220a4228814b06c605d40dc803b06c211a40cb81a901e103fe6f781570a9a1c8c106817f180e027c3b9838f0a9613dc20e868b1a4e14d44c586b50cee10ac29f8e47074e10bc6c783571b4a37d438186cb0aa2383470d86690822385c7038e00815b280c6b78753082e2e6406d8d271a7621e46bb8d910e2614ec381827f015a27442fb8e47056a1f046f7815703fa118c3658c070aa21a2c33b84b706ae37d47068e1b0cd2104470b8e071c0102b664a8b85084a314c10181771836308c44a8699113e34cc68e87af140211146b78417091a195404189f51732036c6938d3b10f235dc6c8853b14061c4c381827f05e606140f98055030e095438785810ac204944a388850722360c31d82b903b20d5c1488551015a280c0f989d10d9902b66f781570e46179c0fe8df5180e118c0d48e0d0d1615ac33b81670aae0ef414c813f02760d2c07f80ad1c8e078c21382868377097c3e4825283671434370414b839a11441b1843b02ea06cc0a5419f8dba301a0c0c6170d321fc206dcc95170a1094611889513ea176406287df0eae036c214413587de0c1207bca0501020b9a064cc1b170a0a5c04284e90de61dcc22c407f83761b4a034cb8513ea21e43758d471a9213a413787cf00c610a2030cc530109015e4e8807f13ee28244fe84d5133e17c402b86dd0b820704286848880af01a468f842513ea280403f89f71732137c60d8c2300ca1b9c50289fd192a227c05e8d330f5e27442f88def0d66391c5048e0101ae195463584db02ee22141c88daf180e0a5c2d480c518e6349c1e98d3b00ae067c00980b71c46360c22a8d490f4a314c0e440579bde27f422e8a051c0225ac26a888507220bdc6d7899f000a0a3c172833b00c2388c24187ed0d6e1e946a484551b0603244e782a30b720f3c02b81a313961ba416c88fb11fa1a4c28c8593095503d64af893f09c103ae6f78e0108aa14fc6a38d49050209d445040c39732047a060c949055101ee2e6807a80ff27d40348a0102ee28245018d6f01ae347c2128a051b5e27f464a80c11b060ae44fb845d075e25ac26f8c1b1846225430b807f1c46030c0358135020a301c6f7829718a616a434c81c3113e03ac32a810b06b2363c29b8da50a7e1c0c14089d11c8d030e4fa80691406282406089fd08ba28141d7807f140227dc38b84df02ee306c4b58301173234cc6c18c951b5e221401f80d71a3e1124172830d13a237bc7118b85084a308c44a861714060ae46b789f51c8e08f4220843d0d32227c32a87af06b214d429f82810e0636946c7815d082e042c35b82731292038c603828280ff2814500803f060204941f081a5044a0ff40c0830503da115c172807f0f5a0a7c21c830d01ba0fe41b940c193ee27444fa8069140628244fe8a01140a2a2c180803f12d6030c07a8e231a6605dc5c2842509be306c61188951c0232546d783911ade035c68f8e4718d61b9c44f865506b2096c6b789f501ae19541ac8e471c4605dc2128c23112a25ac64a8885072208a411386b7018225246f78c07052e03da12dc449044637bc5cc809d18a6317401a842d0852) (q (ReplayFast.packedGroup 6 0x37bc6c1869f036e199c68f86e7113e195469987af018a349c1e9814f1b1e14e429f8d3b18d613f405286eb0e0635dc3658d8b0d9e01b4403402794060ae45cc8c530a6a13f4052853f0dd61c0c02a402198d600145038a0903e6347c500839113a2282c6d784791bde301c34f8c9513fa34cc7238e231b06035c5cc80cb0dce227c32a8021000a281c50481f31402035c68f8c95180e1a7c4fb80e113a2282c23c8b9901961b9c44f86551b5e2a9c0bb8e23004e35b40288d27013d009e4e889fd000a282c23c8a09140e38040f98d1f1a663254603869f14022e6406586e7113e1ebc06b865518d60e446d78def1c8e388c1ac802702861e646398c5318b900865018d6f05720d646298e0100be31740e7814f18e6006c01080a90f3101465038c531c0234cc64a869f01961b9c44f87af18d60e446f78e471b0634ec1e9845500be03241d3805109d210b42198c1a8287008c3ef85f881c327dc0028a07141207cc68f8a0113a2282c6d78479180e1a7c0bb8c951a66391c71189f5170a035c0db8b990c2e055c70089d1141611e40028a07141207cc50089fd13ea2e646038b85036e035c4fb8d1f072236bc34f8177192a34cc7238e2318d61b9c44f86550f5e03846b68c5318ba31cc0bf81431a4d05fe7008def1a66360c69d83d308aa017c0648021074e018c27e805082af280c6b78c530d32317444f86550f5e0d6402f8417029e0324010824900c609e20a1c0c50f3212fc13c40e18d3e06dc373889f1bde34cc6c18027018a09e45d68bab0de61dcc2cd80e10f2a135c0e740279a66349c69d8d830caa1ebc0a783591b1e37bc6c185390a7e009c22a406d86ae01b46d040a598d634cc6c180c509d2349c3c88d3b074e363c2af40879a66066436886bf0fd20572036cd1f140234cc6cb8d99058601b44298d4708bd009e6f78a070036036c0a18156800b301c34f85f5192a274450589fd1a66391c7118005140234742228765010e009c4e789cb08f22a9c5028daf0516029404f8df11412380462982030a4a0c8c29789f708660edc0838699113e0f1c08888730f860bfa013c9d11416021c22180051402111468e89fd020a301c34f85f5192a11746998e471c4627d40db86170a4a0c8c2978a0903e637c423c8aa70eb628146d787a1036a0cac39f809f030e380429685810b9a0b741f88699004e0b8406e889f061a0c240cf4087800a28042228d1d180e1a7c2fa8c9513a2282c6998e471c46360c5018d6d010e28240f98df108f22a9c6d7809f18a6349c1018d3b0a4a21e4191852f06b227dc3ac81070302053c6c785390a7e05fa0c8cc7f1902008c36084cc810f35b450180051402111468e8c070d3e17d464a89d1141634cc7238e231b0627d45c281b70c2e1494191852f06b228240f98df11b5e027c6298d270d3234ec44f8879029e35dc6c78d8b0a72157c29f87030d9606446fa83571b421c346cb8d99058619dc42980030fd227dc0318c6b173213f2002c9d1141627f422e8a09140a001423c8aa70f420a2c0408187010e110c17781650eb60b942bf873f025a1d940c94087992a301c34f89fd13a2282c22e8a0508f21e846298203020a28244b5808103522e0c0db8699113e027c246852b000a1b7c4548daf154e0fac0bb8d331c8e388c6c18a031ada143c1ac814f1b1e14e44fb8b990d0e1d6463584fd1836097407b8d770abe362c381827f035e00e404387651a3e05fc37a8df106ae172c6d0870d00da0932043c9d112d6391c711817f1be2267c04341af8a1e061c04085810b2a077c08e86f50a0a0d5c2c484fe83271e3417f407194160fac08286f70326126420082b100e21d4418d857106de2184289400593a2282c5028a0912d627f408289f5000a06a601f82f714160fac22e84790f420a3c4fb81870656077c0a58217037610020cfc371078d064623c82ae82ff38046c18d770abe362c38186cb0dea09f41ab8e131c2a368448883b90d610576436888282af135c352414f9a6612c403f407b80f20adc0f740438c0a010c082858100f5052e01f83eb03be21f20a3ca070b0e16242c6858b0b2e1e9a09ac5870a2a11d2081ce010d0103fe2c884aa81ef34a469d855a81e3041400240eb81920084031402399020de463f4021804600841ff40db812a025c45140c9815e02cc451401b8032006c1ff40ad940a0b8404c881080ff105c290810a80df000423f406993a2282a02fcdef1b060ae41644057933e1b742e0841902060aea01dcd1d082a10ac1d34001800227d43328a09007607cc50040559c8e18ec1ab86f4807727d450280010436198a000ca09110a0e440bb8057170a10944fa82611a6627f40c38185192a314c1018a051b5e27dc26a84db1516137c60d8c23112a1a64246889f007627dc26f8c1b1516136c26a8daf140a015c4fe8185030e28244b5817713ea098401f80f7000a17345cc82db01b600041f0825500aa1c3c4fa803f192a25ac353805f139e02dc2dc83cf00d21d9425a81b30bed01a6239892d090d017e4fa86a7024a0f841ea840707f23804387803f110a360c18481d700be251c4e888290296055c2a688450d59017e4fa86a7170a1094629820302ee306c61188950d32227c246852b1a6612c401f88850722347c0d284731a4e07746f7820d00fe34ec1e98d6d071e301c1cb85351b1e) (ReplayFast.packedGroup 6 0x27d43ac89f68033282400289d1141627f400c801f13a2282c0028479011e07cc503401f940211e405e401993fa325400b86dd000a27445058e2313ea2e0c5028daf061627dc2a0868708f200644e88a0b13ee117400b8613129a191c50181f31416281c221873f0eb500665008d1f04361c5c1728a031ada1abc160850f048e0ba41b380190b822524442899f0dd202cc3fc40199836109461185f30cce1b9c44f865506b209b46358e471b0637c46298b9908521b0c700810f1a4e1b2422a842b02861fa200bca09000a005c4e88a0b0032280423c80bc803300640f98a068033005c4fe800513a2282c00c8a030086281200bca0913ea27dc00b861d0865005e64a8c070d3e2e0c0db89f513ee1b9c44f866718d61a1c4e88a0b0032280c15c8d6f13fa11740bb80051c8e388c6c18c1b052e031429583590a6a005c00c8a030572360c6b78c95180e1a7c0db89f70dce227c333817718360a5c062852b06b214d4635804d13fa00144e88a0b0032280c22e807b13ea1a1c5c18c071c8e009c5018d6f1c4607cc6d78c1b057205dc6c18df10a7e007c3818da51b1e0e840618d28809b07cc50340179402347c136810b1a4e363c6d28a051b5e01f410d82ef0e0609fc02683eb002e1f143b68581066101366f78d830e061b2c4038357041e21e42158b99023d00f64fa8541014e0862013c9f50a8204f411d401f9be2040a00cca0913a2282c5028005009a280410d801908f2198a00cc9d114160014502830b009a280410d804713fa104c01e845d0032007c15682bd058a05d403c8545009e27dc4fa86df0a82009c0c381bd0b020b7437c804904ca059a028c7230a9100f64e88a0b000a28140268a01043600f423c8662807b27dc4fa86df007a187427c403d992a301c5c181b70d3e27dc4fa8667009a347c373889f0caa31ac01e8def00a222143438541140a0014500821b04da2744505830b1b5e05dc7238e231b06306c14b80c51a4e1b241e980250a7e273c23c871705ca35b4357810b08d6363c0a383b50776369438186cb100e0d5c5cc8c530402090443c80e68043360c0104047940a0bd423882e4807b27dc4fa85410dbe28140028a01043600f4023861d0eb1011e4e88a0b13fa04145028005061611e412b85f1030e011a028c9f713ea150436f8a05000a0134500821b13a2282c18589fd140e041401e8479154e095c2f881870eb2011e0de821f041600ac080403d94020fac4fa850f0a821b7c13481a703ce065c01e826b008e1abc02d846a809b27445058479000a27f4026808f03e6281a026caa713a2282c23c89cf13ee27f44fa86df0a82143c431828b040a084c0de857113ea218c2d3850f0bd21534102858d12d61d9402684d31126250439f404d89ca04741a9873b0f7d009e03c804d034500862af80211b1d00966c185390a6a363c15c8d6d0215008628b837b074d00164e88a0b13fa11740108a010eca00144a68a0908f225ac35b85ad03e6314c291833914061d6c1d48899113637c46d784451a3a1b7464a8d331c8e388c21282030a4a0c8c29789f7037e1cac1bf87eb0a0e306c0fa8c23061e17cc25c875f0dce0644464889f0bb2380470a83c680432744505847913a2282c0108a03057235bc0028613192a27f422e8d331c8e388c6c18c530a4628244b58a051b5e0bbc09982e513ee2e64096849b04061494028828b033a31ac4e789cb004e280c505845d0672184c502896b02660bbc11184430f421d6c0c386f7004a0e4c32d876c804f281c6f781f30722347c19184331836308c03286e718ba227c6398e01004e073c3cc83bb10d9014650480050c26008450189d1141627f422e8a0512d604cc5cc849b13ee088c39b8daf057235bc36e8c951a66391c7118d8313ea2e1406b809b013238040b28a071bde07cc1c88d1f0fd6306c6118065078a073c07584288043274450583850041009e295814f06b21b8a010c0050042009c50386dd0c21009e01089d1141622a44fe828b000a184c36e8c9508ba34cc7238e231b0628244b58a051b5e1e840998185030e184462989cf139637c429189f70d0e1d641db8c6b183608fc2928e01004e281428786dd05ee1ffc16d816300220cac200812d016a165418d87b30f6a1c1408e8317073e16ac09a87cf0251009e5c18647048e109468f8c23064617cc373889f0caa1ebc5cc8429021e349c69d80cf07a60e9c6c785390abe14fc38186cb04fa04441b3885d040d008600286130dba32544fe8d3313a2391c7118d8313ea2e1406b84250042281c6f785c11292267c504896b0c1a16f440c88850722190468f89f7173236bc1f68463139e272c47e826307e601943f581bd18d61b9c60d86f1113e10a443686550f5e07940418c7302423804288402193ea001430989d1141627f422e8a0912d628143d08133030a06a2002cc951a6627445058e231b06301c0bb869f000a281c6f784791b5e28240f98d1f13ee03843438c6b00422e0c0db86670dce227c32a87af0faa03146938d3b07a6009c0028a07141207cc68f8d33192a301c34f89f701c200845c181b70dce227c3d786670caa31ac34389d11b5e2a9c4e589cf1bde05dc7238e231b062e643ea80c51a4e34ec1e98c5309fa029402886eb0e0635b436582b90a6a14fc403835701ce1d641db8c1b010a047c1dd815c80a3)))) (q (q (ReplayFast.packedGroup 6 0x6f449b89cf1396064437885d91a4e03340108d770e06362c3658e0b0aaa010c1c787671b4202bc285850d0ee60d5c5c281f508520d2c3618299010e155a021ca0912d60f3c30a8115023a0cdc28387a9032900e6505800508ee281201bca0505b625ac33840259416171c2f8401f800a04945058019004a280c01c8043003e00fc1f080dd13fa281431882250136026416d839d06120a7c0d58828803f282c0028a09003e281c01c8037004a280c4fb8019140201344fe8a05002602b411b812d013a026c04c82d7073a1c3c4b58317110a1d944a3831b0e760bfc0fe87090f8609c40f686f10df6124c4e58346809b001400c80390cc9010e1ef83048073282c0028477140900965028a0b000a0494504801f140e010c01b8039004a0f8400c803f133e27dc11282f70d4e25ac442820d0c620b6c04d8099025a0c34184839d009a267c505877d0ece14344fe80f3027620a43ae85ea809b092c430804d12720bfa026c03f0fb210340cc816f0275010e0028a0b08ee281201cc019000a1994505800508ee2812012c01f140e28244fb80050032280401289fd006e1d943328039140a282c2e383d1059d00e616d812d05fe28043e18a07133e25ac18b8741110a19cc1e585b90e56272c28e4037851601ba012c005141611dc502401f803e280c00280251416001423b8a04804b09144fe401f800a049400c83dd003e00fc06e8a0514160f74192812508ee07343c4822508a20fe42038706803f28140028a0b13fa11744fb8a01003e00941b58d6d1a66111464a8d1d180e1a7c2fa8c5304061494191852f06b20c940928a0907ba25ac3b2810518d6006407e8e011c8e360c0e685f11036114404f85c7030e349c1ea863d019a0fe420386371aee05f407181911b1614d43d88da1113e1ebc010829b04fe36bc408835706120a445cc879b02ea382c06e813f0aaa0d2c01b835f0532160c06387090aae2e142988084804b11dc502401f941600140d08a04803b0a4c384401b8f821ccc3dc401993a2282400c8a07140a001464a801d044a2e0c4fb8b9900ee17cc50589f505161a1c2a084771c8e36bc36f8885003625240218a030ef20bbc172812d033a007c4b58a071292221401e87650ece1edc3c185ae803f347c0de8a09140e0e447008def14060ae46c18d6f084a199c373889f0caa0d6429a853f0a9e34cc3d78c6b18a625ac00286f90df6306c214810f0d86349c49c89cb0b621edc05d804c8037282400c8a07072237bc0028c95003a2e0c21289f7173201dc2f986e7113e282c3338c6b13ea380434385411c8e36bc36f8d83180e05dc3ea80c50a56013c64a8b83084a27dc5cc80770be61b9c44f866713ea301c3ea8177018a14ac00c8a07141222141c88def140a001400e8225051638043438541141611dc7238daf0dbe143c00f8d1f1a4e1b241e980250a7e153c00d89f50dbe27dc2a08a090032143c0028c95003a281c4428a05044a282c23b830b05ca0c0c160846b03a2165c4968768803734cc01c8d2702ee31ac4fe8d830df2306c08f80f700421c0c3658e0b1c3619a42088e171c0e37d41ab80e71106006c06d88ab00c100e64968039004e07442478674809f280c6b7877905720d640a78d330a6a363c29f8da50a9e1c0c3658e0b1c3619a42088e171c0e37d41ab820f01ee047c60d86f90379013609787e88087281c2e089f513ee150436f899f048e0fb419782070072217437d86f102f100e64fb8a050c4e03ba013ca07133e1fb42cb80a2803f281c4cf8885128e014200ccc95003a2e0c21289f7173201dc2f986e7113e199c63589fd1c0228244fa86870a8228140028a0b08ee391c6d786df1b060c942ae80191052314c0de8a031ada347c49b83b70752317437c86fb0a1e078424a865518e6306c24484e71a660d64214896b0f5e1b0c1d18d27004a1e440108d770e06362c13f801f0b82091c6f8893913960e3c3658da11c160d5c2aa8df5069603ec70382990cd2155c20880871c2e053470a401f940a282c504800508ee157450181e112d627d42878325105210fc1d485410dbe17c40de8187003211441ed82250516049414f807107f2101c01c870702e2052200ecb8313ee2e6403b85f313fa380450489f50d0e15045028e471b5e280401e8019003e17746298a07072237bc50182b91b06109433386e7113e347432a8d6f06b214d429f854f1402255425d85c118d627f444280c1042a190c0bb8c1b085203143618d270216363c6d287030d96382c70d86690822385c7038df506ae083c20a87e900461f7c00188a3003a02e200fca09140a27dc4fe8a010032281c1c889f5000a37bc5c18b9900ee17cc21286670dce227c68e865518d6380450584771b5e301c0bb87d5018a349c36483d3004a14fc2a7801f140a08d411983d10d75007e68e8d27140e0e446f78a01007a27d434385411c8e1b7c5c18d83110a251c391801f140e267c2a4401f940635bc15c810b18a6363c27e8da50e061b2c7058e1b0cd2104470b8e071bea0d5c10784150fd2047c01186d118360e9433d846512da163c25e87da803300f44fa8005141611dc36f83250be2157441485c714060ea42f2850f10c61254178896b0eca116a00bc72507ad001650489d11416001400c8017140a0c2c4b689fd08f20b6c047846d140d005e00c80170c26) (ReplayFast.packedGroup 6 0x2ae15c8536811f28044fa84bb0dca178404784c08153282470083910cbd029603f86c28147080c02f408f83da01cc4048288810f2e0c4fa89f71732021a03fcb8303ee27d2011cd33113e1ebc03f84170f32008c34640878d0e13ea042c0e905a501f64fc880d13ed01ee21283e680f31aa434c406d8fde388c0364077825a0b8203ace23084501be208805780ae01ba038c177101d01be0278258808305dc020406d80b6386c12c8423009d01a62a98e0080c737d403140659a6614bc290865480c71b2c70640619b1e14e202fc5f50a49016e723851a80af391c193404f9c8e1982026c15113e900de01b8a04808704644fc403b87da013a01cc9d113fd00d63668a0a803f0edc4ff400180022744505400188f200144e889fd140a0004503845d0f4206140268a09003e00144e889fd0002281c047896b13ee21d40448a0508ba1e840c38185139e147c3b28035015618dc2fb83cf0c0607342868039064a0494408813909a61144186830905561b8201cc001140e27f45048005003e27dc4e8808f08ba1e8401a818710ea1d942fb87c9007225ac31b8191192a02240558c6b18a605dc603837518360a5c27487e9047e041c34c87f11a66027c2588d1d1a4e00ec2d185011af23644222838908a614dc21583cf0c0614643e182d91c02391c4e78daf1be2388c17689cb061e010a026ca0100d61ffc16d832b05421002021c0ff022100e60828a0501e2085c0ef87fe806b1b74044896b0e8a1d94055875f0b6e0c3c276402f8dbe13e200fc001140e280c2218a05003e2744502868314060004503860501f202640b289fc803f00d40bb8a0913a2391c5538a050d0600045038a0308860bcc6b78daf1be20014699896b0e8a1d94222801f1a3a27f4082877b10523254711873f065638041f8894d0c7e173460384c30d3e04b406981b70c2e199c34c852f113e0d6400c89f706ea306c14b80c51a4e033429e8e1303120d0c1a281730e8e00bc09f403594021d841f586ed03d600e4344401f8eca281c501844307d61bb40f5803909e2085c3e485f68003281400f8a010002086c34186628003010c0028435006a00043b889f70a3e015a000ca09000a01a45028683000225ac22389f6803f007c0f98a088087281400f80431412013434180bc809b07cc5004043803e28240f98a01000a1d144b58a0500d2280c1798035110a1a0c4e58001009a027405889f70e5e111c43a822912561ed4021804f092616fc0f68153049e1f643a4404d9412001400f8069140a1a0c00081f3006e2802020c263112900d6502803500b608a43418662806b0014502805f13ee21d400f806913fa28240f9805b0452018404e87710e8a25ac4428683139624ac00087b5008600d403280b6806b007c50481f31402035c68f800500d228144fe8c95170a10940bb805f173227dc4b588750e8a1a0c00087b500b608a40308885125602744e580430926054c1d581ed049e09bc0318263112a185c34c889f0caa1f643eb87d318d627447238aa7139e37bc3b787711b5e34cc1c88e231ade11341ac873118a6108462e8041006a1b742e0862d08de04ac0264035980e09e401a8e0080cb16e41f6405f80b608a41d58a050d06058a02dca0500b61a0c02f8a010436198a030ca01020a052c2e6405f9412007c4b5863480b701a423c8a0912d600140348001088e27da02bc141032901561ac8536803f281400f847700d1007e3328069000a27dc02a8a0506760cf4504801f0e8a016c4b5805680b717343188a00808727dc43a89010086147202ac0550aea01a202aca0900aa27dc002874512d6015c000806880af21d418b405593ee001450082111412007c4b58939088d0006145800080a307b4240404f82d61242026c51d0f8d010e4fb816d0806146423a403984ce281a01bc2ef04461b1c3c9402593ea03940c5867a80431a14505400593a2001200fc28b00dd0076380872a8017002c2928c53047d006668e8a011a66111420d4005803e282c00c8005003a0084503802513fa117401b8a03060228141128013051e0b6c19d8585086e0a4c0398710806f007c0108a09003200145028a07133e1a9c3d640259416001423b8a048043007400c8005004200944fe8a050c620894009814b0b9900960028a0b08ee2812010ca0b000a0c9400e8a09003e1b7400c802113fa11741b58a03042227dc0df8a050c62089400985cd09a625ac3b2893705b610040218671063614343af830f03e90086505800508ee281200eca09003e282c00c8005140227f401c8021140e18342e089551406281400982f3015a08dc04d809905ae0e743878487052a07b400e828c804328043b28a0913fa00e44fb8a050032282c00280251732126c00f845d06d6280c00985f1030e18f419284d3140200840328c2318361be426f80ed0baa00da010c019003e282401c89f71416001419289fd08ba0dac5018a05004a134c5008619037e004c2f881870c7a1b744b589370042010c04e854b0ece058c286830703ea187c18780748043007c36e8039141600141928a0913fa27dc50287eb183636bc22e8a0106d6280c30c81bf0032009416d85a500ae37c46c18d6d088a34cc64a8d1d18a6148c5cc849b04061494191852f06b21a6444f87af082e363c29c853f09a631ac00985f1030e18f47008e4712d6)) (q (ReplayFast.packedGroup 6 0x22144e789f51406143c36f846b03a2175c10983990b1a009c41e86968013314c051400793fe167c4fb8a0913fe280c025851f06fe02bc058800913ea28244ff86df13ee15040de803100960f3c003847b1406272c00f89cf00be143c4b58073105616341d2838109b1002601e8df10162000c02f826d192a2e0c2128b9913ea27dc34380330dce227c33389ff1406012c28f85411412273c502821b18d627f44e884530a1e35b46d786df059600a468f865500120c2c039808d008e06f42c485870b1a162c17582fd18a61be41b382df014a17b470088930746071c08581b100aa1fa429f85330105001e4fa89ff0dbe27dc2a081bd0062082c501804b0126272c00f851f089628241e789cf0006281402f821b13fa2744287896b0e8a21d41aa85f1012201cc04685810b12161c2c683a50ada0bf4024802b05b20e04305833f016a129c0f889a50f7e07b40868161125605a41c38006816700cc0bb80c4807b27d44ff8a030282280c001805f13fe012c4fb851f059600f4357808c816327d44fb89ff13f218743ac40af93ea27fc0258a03140e050405740a99bde015405440af9406281c4cf8a0913ee147c1bf89f50a82273c28786df059606542fe803d0e3e219c10684a5074a0b6416980bf01b2037c16880f50c5d017e4ff804b140627d44fb8541141225ac03480af13ea27dc2a08a090112147c43a86df0a1e25ac3a2805f00d20dfc4e782cb079e06f400f89cb00621ed43a487cb02b61f340c688930fee23e2057c0af0516111a057ca0913ea27dc2a080690dbe280c287896b0e8a21d402f851f139e0e7c1e781bd003e272c01887b50e921f2c0ac87cd112102164fa843502820652034c9f7062a0cd202fc0bf0f6a037c042403d93ea1504501850f0dbe28244cf803d0d4601a200bca03133e005a025c9ff000a27e44fa861d0dbe13e44fb402d888602ac016804b00bd02ae3e282b4815314fc0364091865607ea047ca07110a009a039c003140a086c1aa8543011901b624b870300d9018e6f8806280d327d40aa884880c7018c034805b04b2013c0398e010c9502360468a0480db281c6f7839100d9023610d85a0811725cc08b4087879a022c057808681170ae402a4083879a153c2078082810f14fc043406d8a9e01b2043c54f0107016c38182590fde01bc0274071884a01c403d40758792126c11540739c3a01d2037ce1b00e9016e711805a80c30d640304065810614d202fc15f1415015e4e889fe809b0a140324041913e1234032403d9406267c34a403b8c8a19242304033808201ea001ca09140200ec019800306ea27da01dc9f5140227ec00189ff006628244fc828b0c9e27da019c9f713f627fc00289f913ea1b7c2a086f9037900963ef8798800727d44ff89fb0006187421989f6800727dc4fa8a0113fe0094502803d007627e40d0800313f628244e581ff0dbe143c431801f063a147c01989cf06fe1c8441d873d038a0e04263878b0eea25ac35b403d9402000c503872713f6267c01289ff03fe27d436f850f10c6035424a809103a900ee0d689fe804b27ec4ff800513f227d430e843313ed000e4ff859f13fe000c30e89f513f61b7c27c89f6800710944fc8c1b00e2185c02f8d1d192a0c8c0bb89f5140227fc01289fb140a280c0378daf0dbe388c6b7808b13ee2e6403f803d0a82007c0e980c513fa31ac0de86551a4e042c0c3820b0df60d640558c53014a28247008003140200944ff81f31411000e5038df10886013429f854f13a2057c02b81231c361fbc38180af1aee102c3f4803b014202e40f4800280df27fc4e88a0a807727e463f88ab031e05cc0b4402593ea27ec4ff86df0116280c0468a01016e281423b866f037a082c49b822f192a35bc68e8b83084a27dc5cc8687007a007c37c86fb13fa31ac4fc8c1b0c9a061c2048177024a0684020807f00f2314c06281310202281c6f786670d86349c0858655004a0d640558daf0a7e2824700854f00760ea44c88aa30e1e0e7402485d102c2063c3cf8c7f04ee1fa420a8d77015e1c0c3f78e1b00de02a46fa80b1010e301c3508313011d00ee4fd8a01140e251c504872313ea1b7c0fe84e5016601cc281830310d6217c01d40b793fe00144fc861d086627da046c08d13fd015e211859f00ad029660d80a513f1022e4ff808b13a2282a046c9d11415022e045847913fe27442f889fc811728044fd808b13fe11e40468a01140e27ec04585bf0b5a2824480872d076611744fe408d814e025c4e884310752179c504408b940a27fc4e8808b08f217c44fe408b93fe274450089fb13fe022c0468a0913ea27dc1ba89f90516193a059c03d0e8502364ff8a0113ea27ec04685e313fa27dc01e89f708f2281c4fa8a0908ba0b3c11c83b30b5a19ec059859715561e8a045c5df13f627fc00289fd08ba0ecc0468479059e02ec2d689f9140227d436f89f7007a022c49c80b707a219b43ed40bb93fe1e044fa408d93fe11e44e889fd0be2023205cc4af13e9023650089ff140e07cc504403b940e251c50487230516023416886f1068e124c01d871d0bfd02d65018243016902de5008a07128e07e41be408b93ea1f0417883a50a1100ce04581ff13ea1b7c431850f05c600f401985fa816b224c25040b3940e27d411c845d0cf60ebc2e940b18ab21e3a057c2b9081d) (q (ReplayFast.packedGroup 6 0x1c64019400793f6001c001400988da27fa003c0070e32198a001c71913ee000c00089f9003e0dd450440038002325460c8003113e00a4000807b0d31000e6c18009001e35b464a801f088a34cc006800307ea14bc0304009800230640054003801a28146c18daf13fe007c0078009139600044fc861d0eca25cc6b68445000634cc4fb8013092e1c0c14e8015013e00646d78d83001a007c004876513fe00044fc861d12e6272c4fb8013092e1c0c14e85990df2044c00b872b139e00ac0de88730db228240f981111be2004200cc93d07f6281c01c869d1b160f3432c8d1d09660bdc33684c305b6026c110803313f900467008010802f22645044015800227e4004897313fe18742cc86f909be281400f876506b6044c00e85cf026e027418b8017003500364ff800113f2002430e801f0eca25cc0078d6d0032053c4fb84df0df2166404f835b022600742e78137013a005c18b4009801a0022009c9ff0002045c4fc86f9001e280c00f838f006221dc31b400d9412000c50289fd0026008c096863d05b6003400a83d10041008e4ff8001004a007a00dc00113f2007c15f89ff013a003c501871b0c121be426f897313962534267866b005a19fc00d8573007615a401184aa803b00044fc89ff0df21cac2e7400f801e12b44ff400f94121c644ff800f003e07cc5038001140a000c012807713fa026404d8036801f27f4504801d140a000c23b800f13fe00044fc801f12ea27dc26f86f908ba004c0568237025a0b5c04c83170b760e7418d82a7005e09ec384401d940a00d4503800308ee0bcc4ff800113f2027430084c304522824096846513ee27fc000801d13f100964fc876513ee00f437c8315004900f64fc861d0115003e0078a0480470c3c00f40118fde153c01e806f0022008a00fc01f00050046008804e80130024505403d8022016a01cc01100c500de0088164806b004401a40138022004a019c01100b900be0088828804f274450540218b0600464e889fe801f003c00882350a59005e096825680030004001400993a227fa000c00113fd00164fd800393ea000c4fb854113fd000e4ff8005001228240018068801327d414589f71412000c4b58005088e24e4003400393fe27d42f180071276000c01089f8800728144fa86df002e000c0038719043a0a2c4fb8009058204b4172402193ea00bc4fb401793fe00dc00b803313f1005e4fa86df0042009c01b8a050142025c0038939125a280c00183e1043a001450481a1140e08244cf844f13ee150428f801700a2144a01bc0070006087438c8a09125a009c501808f00420c942f2893b13f227d44ff86df09f227da019c00513ea27dc2a08318804f001c01087790005002600289f5014e0022010ca0b13a227fa00fc9fd1402007c38c80bc803f00cc4ff800113f228244b6861d140228146d780211a3e306464a8d33006e282c4fb86f9022e133c63587191396273c01c8229010201ac113822109a238046c1845d0b86017401886b31732011402986b7140e37bc02c83c9004e301c1f88735028a01e42168c5302f6227c02085ed0d1a1ebc03380650cb2007a01cc9ff000227e450489f70e32137c37c896d0c3a280450282f700420ca4172809d025a13cc015804301de211c4958861011e00fc2d5403793a227fa019c037141227fc00089f912da18745008033140a089417b847705ca04b44fb86f9127202f403e403790a2282a019ca05044a0bdc04e87190651008e38c8258804328040108719017900865008a03060235bc68f89ff0002306464a8a090e3200cc4e88a0b140a36bc01089ff000227e438c8a091402280c011822909a227da011c9ff0002088c04e80688043360c15c845d1732380462983c9004e1a640208c6b0bda008c05487a100420614040832b0c7d00ce5018a05006e282c0098032806f27444ff40339402281429481dd034900c64fc838f0ca60422016c6d707361272015c9f913ee1be403e402593ee137c4ba84b50e02221a011c89f029e0094011402980e21aa2013c0750d51001601389fb000a27fa013c007127627dc4fa875913f1007e29f818300d9001e00389fa801302543a5400793fe001c4e88a0a800f27fc2cf8009000e1c5c00140098096007c4fe800713fe27dc02b802d13fe012c4fe89f700522824442896b0aca007c502800700060bbc6d789f5007200ac4ff89cb13ee27d401c8d33170632545cc804b004e306c343807f01662824442896b0aca347c32c842500661b9c44f84b1005235bc1cb83910012013443a8541139e37bc700828b010e067406d80c910da1d244d2811a805b281c00183eb03d621d450480890e8a25ac50282ef13ea0a2c01b87b30daa0c5c128876f01560344289402b83d60fac016828b006d00a650480890a3e0212013c9f50dbe187427c401f93fe000c003801f0b3e1c5a00fc9ff009628244fa89f70a8201a2003c9ff0b3e001a00bc9f5095221a2003c01f002e27fc003819b0006017c4fe89d1020a17c40c3821e803f27fc00389f513ee188c3ac89f8802f27fc501800713ea27dc2a3800300be012c00f8abb002e1abc046401f800e27d44ff804b140627dc2a3800300be007c357808c802f280c503899f141222144e789f50a1e1b7c23581d10bae084c00b83a50b1a009c2cb812703961a5a00fca09140e) (ReplayFast.packedGroup 1 0x27fc0138a0500060004504400388ee00144fd86650005000600389f9000227ea003c9fb140a000c4fe896d000e0024118822d140e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080004008000004400000000000000000040008400000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080004008000004400000000000000000040008400000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080004008000004400000000000000000040008400000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 82, 87, 102, 178, 182, 207, 218, 235, 251] 0x800080004008000004400000000000000000040008400000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
