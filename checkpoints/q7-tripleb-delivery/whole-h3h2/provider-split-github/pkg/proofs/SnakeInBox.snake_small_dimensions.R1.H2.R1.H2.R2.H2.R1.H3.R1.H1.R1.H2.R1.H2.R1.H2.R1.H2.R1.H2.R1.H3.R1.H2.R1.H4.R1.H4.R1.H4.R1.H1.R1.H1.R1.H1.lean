import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be3446788f)) (.fork (leaf 0xd219c32849) (leaf 0x128820))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19a2744888d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c6b8c7)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62744d893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10aa13) (leaf 0xcb58f240)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2644a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbc5712e0)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1be2844f81f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12581a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234467891)) (.fork (leaf 0xda1ac3184b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb355f2bc)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63746d89b)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622bc568a9) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd2d9e33a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x14620c11803)) (.fork (leaf 0x1da2f45682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc3d802fe)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19224444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f636c5d89b)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xdfdb836e)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63cc6d8d3)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b23544c859)) (.fork (leaf 0x1ea1d432855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda19416825)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd619431843) (leaf 0xcf597242)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c69853)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b45582d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2744a815) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc05792f0)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d459895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c69873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdcdb2362)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc78881)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11b806)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x106a0b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c457891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023c4768e9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd65a5348)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b22844c889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc758730c)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15623c45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844e891) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe2dbe24e)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21e434867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2b44680d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1b235c6a8d3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc32855) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xcd593242)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1942682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5d03a)) (.fork (leaf 0x1762bc5588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16a2744c895) (leaf 0x128649276))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11d80a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x2022043e879) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xdbdb035e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233464851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239462865)) (.fork (leaf 0x16228448889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb5563234)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x132834))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1622bc56831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xd4da2246)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa212423809) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644a889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11f88e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x11e23445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe0dba372)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a432829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ce39471863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x138840))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb155b2b4)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xee19c1b827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3345686d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd159b244)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3544a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45288d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18624c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be35c4f897)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14227c4e891) (leaf 0x144858))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xdedb624c)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b435865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x5)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16626c49883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb956b236)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1622b454831) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd85a9248)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61dc39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4e89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x120890)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1da394668c5)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14e29451883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe3dc024e)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a433865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ba36c668cb)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d239454869)) (.fork (leaf 0x1b62744d88b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13b846))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbd5732e4)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021fc3783f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17e27c4b88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdb5af24a)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c48851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12a824))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x1131a7) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1622bc56891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x123896)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x109147) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644b889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc4d82302)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1da394568a5)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe05b9370)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b452825) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f637c6e8db)) (.fork (leaf 0xf21dc39857) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x122894)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2b45582d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13e2644b893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc157b2f4)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x146685286))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdd5b3364)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0x12b826))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13625c49883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb8569236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1b23542c855)) (.fork (leaf 0x1e22c457831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x124898)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61d439853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc8589310)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1f63cc5d8b3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e821) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe35bf24e)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a433829) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023846f8a1)) (.fork (leaf 0x15e27c4888f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0xf21d432855) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xce595242)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x72064)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbf57723a)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043c841) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdc5b1360)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ca31452865)) (.fork (leaf 0x1a22c448889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb6565234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x114a27)) (.fork (leaf 0x13a2544681d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x103163) (leaf 0xd5da4246)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c434831) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc6d8623e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623445883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2ec568ab)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744c821) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12789e)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x104169) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb255d2b8)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1dc39837) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd1d9c336)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11620c05803)) (.fork (leaf 0x1da2b45282d) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ba36c4e89b)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xdf5b736c)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469853)) (.fork (leaf 0xda1ac3282d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2644a893) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xba56d236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x104a07) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c456891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14227c4d897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd95ab248)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc588af) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23a472869)) (.fork (leaf 0x13e2744d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xca58d240)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1662ac51883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe45c124e)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2b44888d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x130830))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239464869)) (.fork (leaf 0x1762744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xcbd9031e)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbcd722e2)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021fc3785f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12589a)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234467891)) (.fork (leaf 0xde1ac3184b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x14224446889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11a804)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x20230440841)) (.fork (leaf 0x1822c4578ad) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de39c678af)) (.fork (leaf 0x17a2744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x123816)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x104147) (leaf 0x18620c21803)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc4581300)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1c23746689d)) (.fork (leaf 0x15226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x17a2d4568a5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f899) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b924c)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a432829) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1d239c728e3)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x122814)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45588d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc0d7a2f2)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e634c59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdd5b324a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc70881)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13625449883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1622bc48831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea19431825) (leaf 0x124818)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22e44c889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc7d8830e)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15626c45883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227448821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023846f8dd)) (.fork (leaf 0x15e2444788b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba36c6a8d3)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x1ea1d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xcdd94242)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6a054)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1aa2744c895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11d88a)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2022043e861) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdc5b124a)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1722a453889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239452865)) (.fork (leaf 0x1a228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6985b)) (.fork (leaf 0xee19c2b837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ba2844e895) (leaf 0x141852))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xd55a3246)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c437831) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x19222424809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc658523e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1622bc568ab)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844e899) (leaf 0x14585a))) (.fork (.fork (leaf 0xde19c23827) (leaf 0x12781e)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb1d5c2b6)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd1d9c244)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1de1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15a2944682d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18628c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x14227c4e89b)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdf5b724c)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0xda1ac3284d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x85)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f636c6585b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822c456891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xd8daa248)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2c45788f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xc9d8c240)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ea3946a8c5)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe3dc037e)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21c434867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1de2fc578ab) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x121892)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5b036)) (.fork (leaf 0x1762bc558a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xbdd742e6)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdbdb024a)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c2344668c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224446889) (leaf 0x139842))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xea1942a845)) (.fork (leaf 0x1e22c4578ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd45a1246)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437869) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644b889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11f80e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ea3945a8a5)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe0dba24c)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432849) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ca2d452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb0d5a2b2)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17627c4d81b) (leaf 0x140850))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd0d9a244)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45282d) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11e80c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3545a895)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12681c)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023f478881)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16625c49883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb8d6a236)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e434839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1e22c4568a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd7da8248)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc31833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc5388f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2744d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x120810)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2444688b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ba354668c5)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe35bf37c)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21c434865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2023846c8d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xced96242)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e636c69893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x103145) (leaf 0x73066)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbfd782ee)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x20220438861) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e638c698b3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683504))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdcdb224a)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023fc7e881)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb6d66234)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c457831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xd5da4346)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc758723e)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19623445883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17e2ec578ab)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844e891) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1b435863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e639471863)) (.fork (leaf 0x14224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63746d8cb)) (.fork (leaf 0xee1cc33857) (leaf 0x105e04262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422744d895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xd259d338)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12620c09803)) (.fork (leaf 0x17a2b44682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x114197) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1be36c4f89b)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xdfdb824c)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca12422843) (leaf 0x87)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16a2644a893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbbd702de)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021f42e83d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023c440871)) (.fork (leaf 0x1622b448831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1be2844f897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd9dac248)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2c45782f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1762744d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xcad8e240)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744888d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe45c1380)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23dc4644531909a0a6225dc2f709750e561ca841a8a5b1dec3f8452b91b6161c2d8427b870e10aa13ac27b04ea0a0a040c0810aa6292a294ca4d079a0f5404c8401053913a614284e880fb01ec03e89ef1495149e52185030d4a19ba291c2bb0d92181c2ff452193de275a28fc321063a0a7228cca1713d2265c5134515866228744d08a071459144e4f28a010a11143e37784f08a1b201c57f880a8a13277458889d889e72484491829889e3205c40882b489df29240d781ec89d7220c27544ed84da218c275c885056913a613f828280fb01f437144e78c3e248c2ff44e58212042c14e44e385c20b7c14144e1948e072454c81c489bf0e54526426d9496217c1368862859b0b44166828289bb3b047684397872e34ca26dc3971a61135e1cb8d2e89ab0e5c69644d3872e34aa199c333189d13461998c4c899f0ccc62544cd86663122265c333188d0cf619e8c4089930cf461f44c5867a30f225fc33d187512e619e8c38867f0cfc61144b7867e3082259c33f183d127619f8c1c89170cfc60d446d81e6304a235c3b1177911a61d88bba88cf0ec45dc446587622eda231c38117350e861d08b8a88430e845c443a387462df21dac3a316f50d8e5b683b506c62d7a20fc3b516b5052651e8148883b230458388c48837293c505879d12a50f9e520809307c70de407d43d7908a23dc45f43c98d3a2b4434d43c785b60a0a1e2c6a10c1a19b21ddc2b90a8e20ec29d43b981fe29021d4cd450f3e351a1cbcd27057a34a21c1cc250c2a309a017ca4101f600bc080436797262e541acc5511489025604a8a46867f305c15d8c18867b30d461b81478c42291c0a38a4e867330945498c268667310c1728c44819316240648a4882d3300c6008a8d17ad03ce0798bfd17d903ce1dc80f307622efc1d78bb107522e841d08b9102d20cf419f835906ce0ce41998ecf1d9a2c82199c333165d0ce619c8b3c86cf0e0c5a3435986ce2d5219fc35916c90cf619e8b7482d30e5c5c140f387620ebc1c083a107462f4c5ea8bc117862ef45d68baf17462e745c58b7d01e60d8c19f8b5d16be2d645a68169169503ce5b68b6701e629021dcc3b1075e0e045f38be917ae0edc5e78bbd175e2e6c5c98a7917290ede5eb8bc1150e2f0a1dac3b516920adc5a543b5867e2d321d8cbb305c62ed21d7c38107522e7a1c0c3af07620e041b1833f16de2dc45b48b5d16be2d645a6816116950ec61d18b7e875f0e845c643a987520e8c1cb8b8087530e845c743a396ee0b045bc43a1970a0ae45c34397867a0e045b9433d86b20cf45b1435986ce0d645a9436787060d9c5a2438387060e5c7668ecb163d0e5e1998b2c87070ce459d4381867a0d8c5b0433d86b20cf45a8435986ce0d645a1436786ce0e047658ec916390e061998b2a86cf0ce459c4363867a0cfc5a7433d86b20cf45a0435986b20d8c7648ec716350d8e1998b2886b30ce459b433f867a2cfc19f83591d8a3b0c58b435986662c9219fc33916650cf619e833f1d8e3b1458c433f86662c9a19ecb35067328f4598433394722c8a198c009158a002a17cc0091586002a17bc0091582002a17ac009157e002a179c009156e002a176c0091546002a175c00514d6001a172c00514d2001a171c00514ce001a160c00514ca001a15ec00114c6000a15dc00114c2000a15cc00114be000a15bc00114ba000a15aca3f1476295a14eca3d1472295214cca3b147e294a141ca39147a294213eca2b001509de485800a84e71ecc00342718f62001a137c7ad000d09b63d5800684d71ea400342698f4a001a132c7a3000d094e3d08006849f1dc4001424d8eda000a11cc76b000508de3b48002846b1d8c00542338c72001a118c637000d08be3198006845718c400342298c5e001a111c62b000d08763148006840f189c00341df8bf6000a0eec573000d074e2b8800683a315bc00341cd8ada001a0e3c56b000d06f62b480068377158c00341b98ac2001a0dbc535000506d62958006836714a4003419f8a4e001a0c9c523000d0606290800682f3147c003417789e2000a0bac4ed000505a6275800282c313a4001415f800e139c002415d800e1394002415b800e138c0024159800e13840024157800e137c0024155800e137400241538006136c000415180061354000414f8006134c000414d800613440004133898a0022098c4b30011048e2368008823f11ac00440f988d2002207bc467001103d61c1800881df09c400240e984de0012073c26d0009038e135800481b309a400240d184720002067c237000102c611a8000814b08cc00040a384620002050c22f0011027e0b08004813b057c002409b82ba001204cc15b0009025e0ac800480ef055c002407382aa0012038c153000901be0a8800480db053c002406b82460002034c0a50009019e050800480cb027c0024063813a0012030c09b0009017e04c800480bb025c002405b80e6000202bc06d00010136033800480930194002404380c6001201cc061000900de02f800480670174002402f80b60012016c02f000100ae0168000805300ac0004027804e0002012c025000100860028021000d007e002801f000d0076002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x292a297c2c10a5d1dae1798910879b0f3452647698576049217dc2fb14950bfe17f8a4a86030c045254305860a292a181c303149518ee172863a8ecb0ae403a4763856e00c23b0c3d514990f2e1e58a4c87a30f4452643cf879e29321fcc3f9149d0fde1fb8a4e87eb0fd4527446f85ea11ba0b9c17314851d7e0b68a4282df05bc521417182e2290a3aec2bb0bfd07160e28a468e4f0704523466b8cd6290a336c66d1485199e3338a428e0b1c9c524453b8dc6291207ec0fd148103ee07d8a4083e707cc52441f583ea2922259c2b90a750e8e2598705181605a46068a4117da2fc45ed83a3178203245e1475b842a07e2392ca490e422bbc392416b82d6290a3abc8d70b0e10723aac28b05220a0a060c0c501820a0a3a9c7350a9e16d23a7c8bf160a23123a6ca410442014c07d46a999061aa4642474787260a0a398c331098d04060808a4089eb0adc3dd851709e91c063808b6a8aef15dc74b47298aee3a521b3c367172d1ade35b8ba68e4710f422d838708591c7e6ec88871bb51c7646d85e111821efc14c47158f8a0a34460470f8d66066c15a870b85d60a72383cd0d0432342a34ecce1197a33122cfcd971032366225bc88b14b5116e4d2845b149d11b61248a4a88d313c434e82b488c7031c0fc43b78286291a1d8c9e913ca296a1d7ca4d13de27cc525824907990e062168aad08490cfe523809309561af210cc75b1492086452341af836206bc141433d856e13d2068c42d085200ac03580d105050ce641d88370531041652083b914fa0412199c31f06362962079c8c3161622fa076c339096e0ccc19e83a118660cfc234846301e60e041d783b1182630541db80ed1786300c2cf8b9481db2e6c5d7846d178230045d180ed148111b65de8bab17762f445f18bed17f1118e2318bcb08da05a45ef446988da05a42348be317f603cc60a44b798a2316a19ccc6f18da12dc62e833918bd12de1d08c2f09921344233cc5118b10e8625b870708ce2fec1d0846917c91c1e608870588ce2fd45f6446787422f845ef83b707470d8c5e343a186c6118c5e6436388ce1c1438383a107461c041b1470786ce2e62382c6b717511c065b3851b16d11bfe68c82ed1a351bbe6a982eb1aa91b866b087c51ac51b565208e0906fa381a369ca4d1cd210fc73545778aee2932368ceb105f23aca235ceb906623aea234c46317a211ac35b83af1759118e23486d106ce118a368c6b717550ea66a383a9149e097c6a246bd837e291a35bcba3012a2e92358cc01180617cc357c5ed05691aae12c828b04791a7e30e86988d3b1e043fc468b8fe61fe4281825305691a1e3748a448d0725dc4ae440f9c9a103c727467f90420ad233eca4513de1b9233dca450446081c37246798ce61bc42ae46778dc22912339c6f50df213c2334ccd119a61bf452246599bb2376c2e4888f14950f1e16b83c6839307245234657861a038c18946538cd2290a0f6ca49034608540f64651828606fa327ca4d087a0e441e6464d8802100c14e40b7816602dc14141ef83de07e4550872a8c97217c525463989120e3c23f46378bd6296a319c4eb061e18c64468891056918be4638ae1119118ae09683d28c532934201812d07a1189e2168aaf084d0fce527825708020fe454b83f28c4b23c447e8a5a8c47095c195830e8c43137c21345fd9446213c2cd88be8bf733440ed8cd28bf317d42fb8a5a8bcf1af435d8a5a8a63213c29845e58f7a0a622f0c84d0bc1178e74c84af1d3508e611c85e18f7a23022efc581109e23022bbce911d2615dc4f88a4a8bbb13c415a87770fed176e52787930b2217664b5897114b5175e27887f28bab322464f4103820629022e9c867149517464d38036849f1e744d18540847308e412787f0804b009452345ab8b02213c463459783a2071c2d7458991b616aa2b5c1ef1491089e20a8a58806f109455c8428806b115c2cb40279cfa0bd473f4025804e00d452185590b1200dc0128a43148217340828227149218fc2c3856a8b9f2a7c0f745cd9482085408245cb8f72231a2e4cdd90646376a2e3ce4d1c9e25dc4bc82b48b8b290411081048b87041452045c1856a1e044334589948e009c01280370b1203fe5208a7b01fd16fe6da8dc48b7b384c1798e148b533a742d4424d949e1e6412685a48adb16342b685a48b57161c51187b911850bde17b8ea68b530bdc752457d8afa292a2d3c63d0c3e148a2d2c959149d168e52186770d0619a22ccc5430aa5092e1258a4c8b2f0e1c2124595949e16444a98973140e296a2c9ca430cd208a4333458d8b1a290a2c8ca4f12aa2c544ac458f85ea29622b6c56d14851636118822f0cc9162653e8a408afb0c0455383028af71a8c3538a5a8af339342028e4e8aef3a442488e928aeb26ac2124573901a2b4440545718fe22c0c3f742f79d420bdc751456f8f7a21343bb87748adb081c10e86648ad71c8c57a87288ad320544c587f28acb16042d845638f7214ca2b0ca49034e14da2afc1d104560ad22aec813102a296a2adc79f149d15663a18a448aab074c15a455394861544303860d05320ad43de87770fe11546521866715d619921e9c3d1154e0f4a29cc9990a722af42134541900a2c0c401453f8e7214aa29cc99904f629320f8c1f1149113b62768a4a8a6f07b4524453587ea2aac1fb4533908a) (ReplayFast.packedGroup 6 0x27fe69a824b1a6d27de17a83b087ff34d43c48d3687fb0ffc1fe49f3840607f452c46018c021d724f8c2b508d21e044e8cacb0fed2716522820503fe1a1c3068a42938708bc34349bd9ba2378a4dcca49136b086c29b49b3842a158207bc0f714b126be27882b50f231e4440649ad95c6194a4d4ce451ca9269e38386b705ee1ca44d2c4670b5213421fec3fd14b1114e2298a4e93430854520499d8c7a190414c4997996233124cac8170a2215d440349818fe62bdc3fa497f8a8e12ca4bec459084925ee2a6886892e3081c375496b8c1a14ea229c3fd08a60fda4afc5010fe624a40da8ad30b6d13de27b833c8b83292c27684eb0a9a17024aec4eb056a1e043b84959887a189a4aac44f0861254e473850512a3153c3a185b09293118421249479482031c495c21501f512464ff8491149524a60da819f0b65249e399882391fe1caa33fc67f0dee1bec411467f8de61bec37e86f70cfe296a411c8230569249622d8461100524460d681ab0fbd2436399863f0e55242e22d842891671224459490994861d7c5488172920f116c22b8802920b13ec19e49038c92191c14c490186de02bc1a248ff8c8a190c14c48fb89fa0cf247cc2b509e21e4c40648f59496153437381dd0ed923ce3bd869e91df128c25789d491c7068c3d848b5870e2932459c49113ad1d1e1c887468483090411e48a384b608f2450c243047922760c4818d05392266063836f068912462488a4c912b188421d8a4c8ffb00f43b147e7873a1f4a3efc293052a0a0a3eecde31bca17246e68db71b791c16524863f0e661c1224cca4f07fe12641fc451991b20be43a285188fa7293c255814307e11f466dd8dce8f9f36ec6e547cd9b3636ba1d4c3a91b0d1f2e6b98d868dff35cc6c646e18dfe1b823e4ccd719d51dd666b8cf08e1f32b466046d3995a331a25cc4b9193d09d613a8c7a89a7318c63d44bf84ea31d2210cc6318e90ea61d48421097e134c69e43a9875235d2210c6d308421f7c68146d38da21f7467646d18da21f4c66c46d18da21f4466146d18da21f3c65746d189721f3465044cb857a1e6440687d70ee912e624587cb1915122e13a84cb18ed09d625c848b18c900c6007800d056e015413a803081670ae4059807b034a01d2258c6ad032a1c3a0a5c4b102950d8e1b187fc876b0d8c5f883b50f92302225cc36309721b445f945778da615da383c7070fcd224e7248e5a911f392c72c48899c92396243ece291c7521e67148e3890c337dc26b485b9baa37a242ccdd71bcd215e6ea8de690a336d46e3484b9b26369a418cd951b4d20b66ca8da89057133c6bf439799ee0e5a414ccf9072d209e6678ce49043329c65c40ed81da325a405c0ed19291ff65f884b886c71ff41b18bc88ffb2f145ee446b9d5611aa268cea908d513267558eae88cf3aa475743a1874231fa20fc3a118f903b61d080ed19010e8e20f8c6687431ff423384d109920e8c1d08c308ffb107c63547ed883e31a2235cead08d50bde74f82f68aef3a3c2bb47e79d1a15da394ce890e511b4e73386d28e0f399436946b79cc21ada26bce0509ad135670184d48ddf380437786d51c191bbe2de8e18899f350c26744cd9a821332262cd3f09891b8669d84be8753134c37086ef1a720ea46a446ef8dde355a370c6e11ac90e5e6848396893b341c24e44659a0a119237fcd010841134e3ef84d30dfe33fc3838d0e8dff1bfc68e47df99d21f7666a87d3997e1f4665587cf993a1f3664387cb98e6132e2458c608973301c1da448b8f921f2c26584b91852301424547cb98a2314a3e4cbef0da32f145ec436796b20d9a26ecb5706cd11ae26e846b0da23ada235c46b1d7d137626e87c90da23ad23e4c46b1d791b4e3808e7b0da639c2380c0271d091ade26d8e790da639ba26dc0271d05135e26b86d51c21135e2de8e1c89ab135436a8e0e89ab16f470d44cf899e13541d48d5089ab1bbc6af44cf8dc235b2266c4cd099e0ea46a744cf8dde3572266c6e11ad5131626284cd07523532266c6ef1ab513163708d68897f12fc26283a91a9513163778d58897f1b846b34397872e12fc3838d16897f1bfc692449d89b612743838d14893b1bfc691446589ae11943838d1288cb1bfc690442189aa10843838d1088431bfc68f441f883e133c1d18c2d0989107e6288c56876b0ed426684bf093a30aa1dacc5118a90d9e23286b706ce10841da841f0e011f1e739845b1ce90df61be8a408f6713c415a87f704a620223d8c2bb027e049225bcdd91bb6196425b4683949e1e4c341469f857a1f043cc877488db1a8434f43d5949a27cc4f7846d07a91aae15e86aa871b0aec1c6812b02491eb606381a30eb51eae15c809100e918ae52684030c5515be15c807b059201d21f6c2bd0add0e561c38394878b0f1452143e9948e0fa41f681be850f0a0414383d689cf0aec27347a986262aac18a4767862e29f418846eb948a1bac56b86e881ff03fc08143d387a629322d3c9230b4d029e17180a687e30fc452746e78dce2912372c6e514890bb617687668cdf19bc52142fd85fa292a3d3c2bd0ee91e9617a89b28f47255452747a192ba293a3cfc957149d1e3617587b48ef3254c527477392b6293a260c2f909811c863908a488ee32194525476f90c2292a28ac8fd0a2905260a38148847b0af411e476d90c6))) (q (q (ReplayFast.packedGroup 6 0x291257ec83916d92a3616c8ba0935726ac4d18afd085d28ae3db8a2a91e71cd454648a1906e23ca3fec2850ff90e2e1c5825b11412ed60298bb4848309fc1cd8240971313f45c44b6588322d92355c391058a090c3554b95972a29223b7c76f14950b6e0d280cb05b61eaa38bcb510e2e14da5f0c38309a52f7e5208087020113862708a468393051c0e48bdd842a291a5edca0b13bd2f665208103151203f25eaca430a0a154421f8a4d0e8e189a5e9ca2316bd2f464f789da96db288c5b64bcf8c0e14ea5e6c45d13e5162e463862f0b1607c25e5c4e9179310ec2134bc79be61352066c0cd05052f165238213027e07225dfc6a50d31138610a84e0977b069c5374bbb81961d925dcc0bf01860a0a539ca41020229cc0814bb790c22c6a35ac6b50f492ed60558aa697672c845918bb18baa06446384a759482040453a85c2975f377c58ccb190ddf37bc377471591a61c52563c5b5158e16da532c6a514c92eb66018c011757045c5204ba98af2171c5274ab19b2e2ac46cc45e58f7e17923c8c8f70f2112462488a44974f162c5e18ba5963e2fb25d1ca41042a04025d0c2c7149620f43ab40e981d20a725cfccc519b52e76521850515bd2aae527845907ea2aac5bc4b5d8b162d7256ec3d715ba14ca577c8c915ba22fa54bc9ef152d284e54b8a4a87ef139450943f187e2039c1fb46958c3a268c34a8aef0d31210e421884705312e6e0068285007a2e32535c43914d52e662f08298972f0b1c2518638972b07d454285369727096416288a097231d0c5c34b8f81861d8a562c8391589228e1cd88a2971b0a0c05b87628c83145c320833d89f20cf25c5c37d005d2e2632084f4970f236c28285b2970b291c2558650970702fc5c042279c9a393c20782268c2b33445758cd28333290c0ff875e832f065c0cc8a58825f04bc30a8a429703023c3b240a9815202ac1414b65880a105c527829d12ee2d925bfcb171c692df62a582b496f7293c22c83f096f3293c22c83f696ef16742cd8298950703ec54180fc95530c4c554831095d3095414e4a7794960c1453b82fe8f3f293c3d08ae90f3d2dd6049831296e7014407f4b71812629025b7c7350a9e16c25b6c6c513de27825b5c2c106560a725b4c9ef0a752d9e0498a4696cb0b0415a4b6388a20cca5b0c8f7049d2d7e2c38b5d91b623025adc21916b6291a20dc9a308352d6e04986bc8a7f141429f4b59948605bc097c12f14992d5e2ce853096ab2d3c017865705392d4e2cf8d9e96a306a45234b4f948204240448100969b10cc4aa419b858602ec1b58aac832b320c642819503360a725a5c3791693024c186407782d601dc3af4b478f72236c4614b45821a043c52c4241858a096c1204b4381de0a725a0c0910add0bf652582fb15660bf259fc2e505692a8652589ef15412cf6524858714461c924d3c7c7134d218656188608ddf2b0c377438387061fb259dc3ff0dc12ce61ff84c4966f0e0c368c3670da233c259ac3ff09992cce1ff882a96630e0c20f4b2f87060e8a596c367070609d2595c38307410ea61b3838307fe0ea2594c367070612fa593c36707062c963688cea96470e0c25cc36709712c861c1848b86ce122a58fc38302d30d9c0b44b1d90162082383c7c70e0d15de3e385768d6f1f1c35b44dd89ba21f258dc4dd10f1135656184d489af2b0c6fc84d6963313747124b1789ba389a3c4c57f0b060a62125c7890496292a1bac4a708aa0dd4585c2250e612c0e0a18768807305ac01c817095fb0e1c527484194960a64420877b0c952bde34e8af1995232c2575c6fb0dee0ad2572ca4106f204041dc808f00aa0a0a2adca4303fe05aa12fc25f0ab528ae3cc8a2a8edf1dbc57b876c908320fc4208298952f235c54b4a57949636e42e48a5695c7292410981f495bf1d0c3334adb9492085405681f295b30d9c1c18ad589161aa42ea4ad3888a2b462138abd08512b3e3e18acd91ee232a562c8d311812b063db87bb0531202e1c180ed90162b1463889ff158203b2562c41f01d927fe0c88c5c89bb387c26f8e20870729346128c2709ba0e0c52244dd825e290a1b3c3670a0e13721ffc3ff13fe292a561cdfd11da37ea560c3a3074125764ae8a4a957f2924056821b14112aee3548c5e956f095c18e87668f1f1ddc3c787a6955b0d3c1a240bd817a02ec4604aa780761d8a551cad30b652a865258789152f153c325443f887e2932549c73f0e921572547c7f304d61fc2546c74b03e108ae29d822b0dcd25ae522874312d52a2e01f8762950f06d40cf85ae8bcf179c2974495892a120423f4a7f887a109a4f8c4f113e129ee21e8a4c93a327443fc4a7988b6201a4ccc817133129be250847e878b290c350860d078a2b2c3374a6b88662962534ca49042614da533c9ef0dcd299635082b494c7395472b85791c7a390a530ca4f0276100c29a44bb891a12ea52fc54d06c5297624784c094af36f41dacdcd1bbd0d8e52286e515c61b9a0b4c36302d20ed252acd771b151ae664186b91909064664181911909294e6ec832f1bb529467188e42947f290451dc09301f528e664186b3190928de10d81f08c6337643188dda945b07740e3876c94571dec3d34a25834606941414a15841e07c2509c087014d28364038afd1011266628189991301282652481ff03e1281664186ad1909) (ReplayFast.packedGroup 6 0x16d25b5c8d70b611ace59486b2865737641958dda8d67175455d8bb28c6337646ed8a5316d618c2356c6ad0d660ad2686ccd119b511a64c0850108d128ee1b78a3a9a1727bc5224d098d921b2c420404b9a122922012c025009534260fd820b03e90ea61d487cc9a0f25bc4ba8a5a9a0b161427d85b09a0725dc15a420d841a07c2680c82f11ee231a50aca4903f6285265dc5c91b6d196e3a189510cb614ea394c7290b511206240848514b12fe60da8cd4976732645e08bb295b332645e08ad8934f178c4d347cd97f21f3259bcbc119322cda428cbf910a116fe5fc85be965b2f0459643a9978232641d44b2997822ca2593cbc119322c9a591cbc119322c8a590cbc116412c7e5e08b1e8bab32642ea4b1d99322c72405cc991016329e6538cba99ff178c17b45a98bc616a267ecbf91b61329664c8ca4994732646514cfb97f236ca67cc0870e4d19e654384eb056a09ac3b8450f8cf2143c2ae404b80961d8a67bc26d19a91b6613686d8806300fc0184c17810e03f2375c12b0ed1081e37386eb0922305a098ca4f026219dc1178207160133c6097853a99db08440898bde826b04d43b44ceb949e187409885a5045e19da098c2230466169207bc3d101ee0f3409883d0876f0edc5ad4b7b89562dea674c7751671338e521804719c5339647f88fa99c7290c095844902d5332e12d831097a320e45e84ab19562360a2f1c5e3148d1a76665869c99c3335466c48b3891212444598b1513b533662da8ac90b71270e11989c299af076452346d98db21d4c2d881930abd335629d855f0dcd333e09587b09937292c41788d70ed9326664c818f19352bde65e8cc915ed333608c80fc998f2dfc7224cc38f821f0c14c47418e822e1a660c7c9167502ce04882c9016532fe5248215177214da65cc283016e138c3d546418b0a1f0c3204caf8e8e109a656c517101132ae3c9880895030c54540831684cb0994138879e994333440ea8cd2993f07646548cd319622e7a64eca49192f08540638536992b08540ff80ad03f109ce13482730f3d322e44e812d02dd322614c88430f4d2f0e52480c714d12e965d28bc197822f0c0644c879966331460c4b5184a609bc3cf418f96a2063c5244c0f8126303a640c74b1b1d31fe048830c98fb13ec3df88db0fed31ee1c7895898ef292c46985d298eb11142144b018b4a2c043b94c738496092454b4103948212ac049830f1482097c12b825d09ca040c404403b948600ec0b54b3f8656223459f41038a36040a637c51718d531b6520821518912d262558b4898d716144824c6984ba12ac5a5472594921cd43924c6794921b143924c6581262aca631cb5d18c3031c5204c5b9672010e66d8cee8067290c022875f008600cc07e4c59858a0a0a62bc5f90b692ace559830c98ab18ac6274ab395660c3a629c0670539277e4ef89d498a3295c58c4c4f8a3e2adc189808905392a5e54b8a4a989b04ac1e64c4b8a360154404438d82860e3259ccb2b16712cee5958b3a893b2cac24e4829965620a21cbcb2b072d0ea659583a8989329041b782c3188f024c3d4802f0a3d3116526848907121d824efcaf313bd0916525829d0a3e09141814c43970a068c5234b3f967e0a7253cc45714f1310652080ad0222040261fc6e70a7616bc0bc855e987b0c4c188837d04be2032330ca450a9e198261dca411873024c5d143fb828a0fea61bc31700c60c3261ac43f087a2a3c619c505148530c629882bb16d930be58888c6985b239c28285b0985727bc41989d885970b0c165841c8a4320e42904c29944621144ea455b9486011c2ad4c2394a618c4610c2c10c99307e27884690a0626025dfc511177d30765758a44983711142134a8594922b8c5428a688d7f320c35f8c84904b365c4128d9898333374654870e97eb1f0c28b88028c5f234c3dc862e95973934727897917e919be3378acb0cd9305e1e6812f825e29124aec15902ba257260aca450a8e1b2c29d4b7d91a6172a276c4ed149501c65238215038a01c435e409981321d82276cb7d09d9304e1fb853a982311143134c0f842a1af2606c06703892dee527814516f5172e47b85ca9817021c53a4c098d921b2c14c4c07934214da602c09306de0c325ffc5e90bde171a5feca4106e601543b180d707712cae67e83f719f52c5e58b8b2b17f72a7463c4b2b9656324254ecc83190a2a746384bf99b5a36ac5fbc2cb107a292a5face4d16ca393a2c1c58312092fce52286c513de153c09787350a751b1e0d982b488e3124423889dc86930d141a9834914b113de3df84f6831f1b1c522418b831e062c52c4bcf94820dbc0174661948a27bc3a186c9179d197632e86610a752fc662f8be117df290c6468c8f032231c42104beb949202ec5f4c1ff0b9f29242e781f0936726cc5244be78ef60ce43d34be586660c525f1cddf1bc21c7c6e487ce97430b2c41c8a4a951329242b58a8903e9209e4138cbd19912d8e16582c30e9d16ce4698839119506f62d981bd0b612b6e0d38ada8e43117c5b141ef83de1c8226ec4d709b92c6e26b8b1a9673119459c4b319662324258bcb2b1925137658b84dc966b2c5c71b43ff966a0ffc267c4cf1b012e4e59a8d7c8e972cd46bd44d59bea1352066c0cb01990fde3a58a4481930324520402180420fda5b6c75505061d1c5c948f591ea)) (q (ReplayFast.packedGroup 6 0x69c5cb41df8f8a234c5228a4713de128c6898a41118e024c1be830d0626097c19740f79ace00ae521802b01ee293c52287b91446282c57e8c191ae6167427940f7948a27bc07b84570f7229144f7845b040e3632015ca4513de00ac52280f78d8a29e4522402b948a27bc52286c5149a290c015838f148e03dc16c8a4f11a610f45118475083a0f342ce859b025e13cc6d684e71142351207bc389149a31ec52784a3149a0e3c21e8a4508b629043dc81df06de369c6d48353015e367c6b184f101ed0e2646987b91446161c460432f8f721e046b182b504a713c46cd402b948e290c526838f087a291422684551482094c16c82c70c5e0df419784e30056234c1c48d130a9e2dbc3a9826d0a021aba015c02b084d094e52088d307b20dbc5a482531b4d0f66317837d16ea094c5a4402b805600b407f432f83560e32129c3d9188a358c1294207949a10f41c7848917e5077e2518a450e6a153c36283d1040e239c5278a4d0a7608ac520812f1b52369c1e684891ac21dbc47a86d70ef60cbc3c48b650c3e077c2d240f78126195c4048d650a3604cc07b4dad8c92240c2798a2a9acf291c6b38a409b1b347c2788d8c9b4f0b646d34dab997a2cda2c1c5170b0536a612f879d1809369e1b78b749a3f153468f4d8d941a234c6c64d3f852634fc3ef44d59bbe13526d0cb3b09a9367e167834f1202108c25182cf069e0dbc4808b7512220bc423f4d9d9726363a129c4570f72116c278825309e229041be87b916ea2d243c0825f056a366e28888089b2b29246c9cc6f148129e62a787350455094e22b8a790ae6144412982b492f722144bd49af89e226bc2888a0c9b1b14442e04d5d980617e460041af94920adc68281af1ab92dd62518b749b13119c2684d8794921b1459ec7351679361630e87a285c3128c1704d0d97721d6a51cca391a19360647384fb16dd35fe58f84209aeb363c6b5cda3166102360468764904b352c67e88250f9618546604cff91ee18ba67ccdd31bc5327e027864c98ff0dbc3a6c09314e50306060874c9833166c6b94bfd99ae33e4523438982120434085838897e72fcc1e64a39997a291c51c8c9f183113b60ad815509d91b6663f8c828daf292c36b86d8851f02e41478bfc97cf1ef40a98be6973700440078b9a87ff20a41ff4cfb872e0ffa599c829166533d61cb8b32899333fc264446799fe119a428ccfb10a1323e67d8dc2966333ec6e04b1796623292533cb171949127667a849c8adf323c65144af895e291a040ca450eca15bc0408a671495346e1368d1a8cf319e45254cb9944a32e2643cc871c9934265798d08945b28b45254c638f72318a61ecaa91879358e6b18a4a8f031e045254bdd8d8a2f72689c0c91a2531be0d38c9496f72dec5274c6b8f7e31ba4aec15f12b930d621d8c3495b72b6c5244be389be10b2010c01f004114d63df8c6a871714d452742c5858a0e2a59dcbe314ad104e6b58b3a8823104420984e49ae7234c5664b739482042c5b940f781ee03fa4b8c22312e1341e6838e4e84a3094411e4b27964e2cea6a0cd411c99305e5208bab182d35c666d8ce899db33b45204c879c9e171c5ff896f0c6d2ce665e8c86966f2cdc59c4463834e08542314d198b02161414c466999a2334c3348d18846308c43d149a79112269a6b6c5d50da535ae6548b269ad330246154d679492069c64e43b5876a13520c1c18503060412536c17114da05ba5f8cbf1194533f66d08cfc99c70df40794389821e0e22294ca4303fe338a1c4ca4d071212042944cf1948a09b4684822b19e10a7e14f829a993f17541758c9f03292236601811918011e063c0888d18ed2a46526876115220f3a018c0c30061065e0cb829c9acb2904049850b0a361dca6b1c54d11221dba6b0c4910912192a3b9c30d16aa097c17284f110110d4e223848506a6082426040f7949a043408780f709c9143e522850f15261b9a33dca4513de19ec3b9822f046619f26a3cd471481142e2858a409abf334433f8cd29abb0fdc2b54d5b86de2dd251cccbd19b6306451c86149ab32cec6abc7c903b33344669861503b207543854d55966a39126a9c1fb03f128e651c85d49a1f343c2d84d5184be2aca07bc12d01ed2d4e5a98cfc9a9f362c6a54d179a2e2902196cdd91bb60c9e193832d14b1353616183330f5133ce679849c81d301340744c8d991a328a63fc4b119090b861708c7e9a97367c67e4d49808e06626a3c22107cd35164698b770839350e21085d488d3239c2344d419976393a69fc0c1170134f62ea8cb2967f17543874a539bb2376c5298b3e9a7735e46c54b3f91222cfa69ccb191aee377c6c58d339b9a34c66cf8cfd1b7934be17586b09a5b37345d74d2b99de2ce261bc5d5196633125a1c317186e2d0a694c09300e1349e60485209a4b024c3a64d2384b208f24d3c9a9134d32ee20b8419053911a6278846897c736fc6e68be31976377a3fec05301561ff2339c6730a1d142e0498a8289ef142c27b4d218c4a23223e6c7cb0f99094e13482530ba528b6522854d145a0d8a68fc8850edd34766688cd719a52f76524818f17ba14da68dca450e8625ac678c8f50569303e6078a4687a31d841e8849119e134663798a5a9a2f2d140824d1594861a9427f86528f1b25dc3c64d138b0e34464d98a408d6731c43594d0f8326) (ReplayFast.packedGroup 6 0x314e40b88151022204c72d8343067629040498ba31b660a541498a25068234fc1ac875b07ee034c2da85f5148a1b141d88ce0980b2e5c4e44491902e2054408881301262914362892b06b215242a784f114960b9428f831316ea0c04257849113b524ae5228cd919c217d41d847e78686396c5208215179e0cec0498ba31b660a541498a250682116c4d18a4f09561a2c69f875b1ce6290c495468b949e0e740a18b0303960fc404b8c5281eb396c19d8a410126251c28d8343174636cc14a8293144a0a341a087c50eb6315c5218e731a7e372c1a082950526396c5128a411b660d0c19d809317461d6c62b8a431ce634fc12f80f508b6268c3f38a4e81eb097c72d8343067629040498ba318ae1a2c2f68db3148618fc14a8293144a1d6c1fb89470a36288c14683410f8a201c50688f111fa22ac4588c0515022e1c25784a30952126c07a89f31cb2291417a872b13b61d441d84c578686290472d8295052628943ad83f70676024c4a3851b174636cc511828d06821f140ff8201148a1b1446d858718ae07fc2c388db148a080405083f7042a024c51182bb13ee192429888cb11ee23f43b9825f1b97202422d89a31cc629324fbc2bb0b0e236c3628a2318d61cac2988b850eb21d444658a4f11ee23c44d1880904be372c54084af094612a424d80f513b627dc52c4c579a7e0d646828c570e561d645268723100e283440488ab04be1dca391c9a30e45315e2c388db1446191c29888cb11ee23f43b9825f101224ae4d18a4d0e471c8c52747738b0e1b1405083f7144630145408b49095e128c254849b11de03d452789db14b213cc4f289e905ea150c62b468b8686290472d8295052628943ad83f70676024c5d18947042a36cc140828d06821f14521863f1ce634fc15d8e7d148a0f1434588a511622ddc4e882370ae51a2e36282bb1482024c4a3851b042a288c5c4890d0a622e143ac8751149e268c495850d0ee620244788897095e128c3458e7513b539f631f851b11b6161c2828b87170a1fcc2f98a4f087e268c52687b3072611b40c2842c9ceb262c1d84e7386b2034c29f4db3852a0a4c72d83431b662902731ca4f070e050c581842d07820e2a495c8f7049e290428d80931255396e6c38a449cb31b145224dcb84be1e746024afd9402144c5cb8afd149530166028a40979f29040498bce8a7b14f46e54cf79a1e33da725c43b085d2a6621d8cae8d671acc6a143f5949e0fe454c83f480bb019402e872680c701a403187269c93290c3038b9c88d7290c222846a8eaf288c3ab4e3b94820de407e4e39802e004427184a3061938a621f84269c3b0df41b788c29083291452589ef12a6153c33085850b0221026d3ca41018e0dbc16c8a47042a30146d38093005e038c70dc0710539386664686a917e1350e6388a4318ba1aa46a14e158b4e0a62709c18f034e1422708c25f0f3a0c42087ca41021e0da40804e0f8a8e0d8a273c6cd09cd1c1652486c50e0938361be88f7062504ee527829d0c9a04ea6f0cde116312da65b48a449b8f20e452582471b8d382652080a90506014c0824e079a1e1552702c1450442072a626c4f3053214c434f475790721d5a54bca4b10722a5a0ebcc4d1499008601081cf03ae2962701ccd70041111e1af84469c031ee460f4dfd87ee07fc2d84dfb828e1af26fcc01f0032022428f83129bef153c46b85b49beb2e941c18df398f2323459c4df1949e096c1cd8b7a9bdf096c5a44de9948618fc1e24de7886e10a26ebc54d0dcd2c9e65e8b269a0f341c7264a6d94da290a6eac4df071e27626e7c38708b210b2193cd6f064d372e2ab84b2832b06543548a4280e7027c0398726866b12bc52380930cad0bee17f8bf705fe0bec46d8335118130a65058c289b8f2e8418e8a769b8b063c5348a469b870adc3a34dc186260df44014dbb80de026c3934447888e29726daca491b6708545128536933f20544cf8808985f30bc5a34db1948a302c6d7cb59148d15162a28c2c9b5b164c15a409981320f326cdc82f19fd0a2616b82889b1b16fc42b4d618a8a2b1a3d8c12f0f613526352866a9a4727bc2e046c7951e1b1a622c6c51446148260bc6c5182727bc4e444c99482305c2644b79949e05145bc4c0b8a9e14fa5acca4100b208845ac4bf39cba1ada09dc13b16f12ef65f08b658d52323230dca410212302a300c61b0c012d6652083790a1529e61b58344939b248451549c993b62c544eb47cd948204245ef46d799b61272357c9030b0519ee3a58d748993046414e4475974a11d2242ca2317a112066d1885088eb2f84646446b9a92290a1ecc90916b2304a1c4c3f703fe153c68242898512348a1a9c0ad14110c9e6c1859f0f990b7e0568a4083bf0a0460d41af899211aa07bc8d71a263402015c0f7148600ac5248a4d071e10f416f8a47034e290465f812b08ea0f3207bc02b01ee234c3dc88f7148e359c68988c681ef290c0158a4911a629341c7843d148a116c07b8157035e00ac5248a4d071e077c2448bbd148d077e0158a4d071e290c52289ef08aa11345248a47034e2ef402584850902153c3b78a41064e024c1b487a8835f109c52381a713de36545cb854f1a26077c14983430ad606bc1fb8cf083bf10744e489c1139a19ea07bca4300562924526843d071e116c07b84270c4e077c197ca47040f)))) (q (q (q (ReplayFast.packedGroup 6 0x82e105821714b1332628c855c987329041b78c38990f235c6804c559992337a5decd83174f167c6a74b0d819220bc5be406180c201a41894afd91ae153c2dd49a7895e128c4ee48018bfa31323b0c58918c11b1e39a8eb08d07236c2e54181830220322e3c8c3161a2302296c4df18523662238c4af08e10f7e5228a4b107227bc67b43dd99421c2c30a409981320bee1c88393052f2ee4520424391ce14b204cc09906861b1a04cc6c70f8a288c5ae8e59148a236c0648a2314821b1c3e288c306fa34bc7528a4b1b5a0f7c1ee8dad109a213c7558dad019207ac3638a41015a0a5c6cb80990f261a0c4bb85a5095e315204cc6c71b5a33a451181eb1a5e3a945258e5d1c7a3ab45d3838314ce202c6548cb5104e032452080ad052e1cd45eb8bed0f8a230c47e837d17ee17246dc859f1b0637246f580991d4a292c427884d1482090c5de409981320bec30a8e2d148e32f42448ea915fa332474389e919be1d84052827f150235bc28f8b33111a212c59685bf1c32215c6588bb7198a336c24e874b1b1e368c5988dd11bc62f1c5bf89a70b8e321c75847619482213c4268bbc87bf03243638a231d4a292c52080ad052e1f14461884d109e0f7c125824904862ee415d83d30a6204ac63e880114850f7e75680c90d8e290405682970ec10f761ee83df16ce2aca400c80119c93ac62a48cd885f7292c1608d0f0a3e0d6417d4ea99d4a292c51181eb09123aa4757c4af13b90a5e21e82969d5b288c426884f1b5a291c75484af08e23aae4918ac0999b29040278ccc9d5334bc0648a231482024c36387c511860df47528ea7949621344278ab3014a2ef2752ca230d8e3a8e3e280c9158933a636380c9148202b413c862712b233a26d6ca41018e34bc06486c716931f145278a41018e236c5118b5f0bc2177c70e8bf7177a02945a48a469a5f23dc2c44297852e33a621f823914891ae65d686b91a5e06525decbb905762b02244c489058e128c23f46c798c229145e48a7f1c52094606482df0473236c52185050e662e1c29f81bd0a8609443de8239151e257c38d8dac84a3236c52185050e66349447f860d0c0e194c2f286c6847f08fc1284b3795b232a43878ba5177a2ce45228ce9166e04d668e861505d60652094c1290269321666188f710052b0614c8ac10b0512c66428c8319a2334c68e86fb09613a8629a85309d3f086c056820303f13a767428cc09b3322d4527459d9b16352c2ce8d989d0b3474742427b887609ea74dc21907ce291a74cc28515153a1630a8a470582328414e4e83829a179447d4d8592f2361273fc7550849017e02f8e7d80ce1c9a3edc8450fb510462088b449ceb080c2604e63948a27bc2a786e69c3710fc6cbc45b085931560a38c0e97b70a5401243f3949e0e1c22c8a6114820fcc09d84e515e7013c0824acf86f61cc24eac43d1b9d11be228845f14b1036606c846e866b12bc19a8df91c352096255838718a9207e14187470dd5193e52682430c9d1f6e5058bdb15e627522cecd4b104a207c6cb41bb856206ea0bac84502ea13d646d85850b9506ee15780fa83732c642e48dde82eb31ac4d184f5117a23dc3e1879d02ee200c1468161159e00dc5264161934605dc42288f70f86058446d84f5117a2924520836f018e1e74401828d101e204440b817514160ad42ce887f037606e452385b717d61f6a567c79d1006241c5c4861d1486106c442c4df12b229323edcb89148516760e98885039a292c2db82c3155913d642288f711b61f0c2c288ca82c3167432484f5144621142ce8acf0f861e7447b87db02c2268c40748fb8c8a23ea6fac37d0e99372e5ff8d069a4b290c47f866685230a444a44cf79496161c46b87350a9e33dc3a94d1f949a10f43154d0d84be1e745404c058a6223ba1b6c36d0e612ece521812d031229b23e9ca4f04ba1f4a359cba50d652b6656c8bb314852fc612e87e697cf0e3c52649a18a36268407d4b17962e320c5338b2f1537317c62e8a9b19092cde59b8b23964637d21c4c8d30711094e0ab8252866b282c19a49cd94462b122c1c6490b0513b668f8a4a89cf057427644478c8e139a104c209088d20fe41f89cc97a305445f34bbd977a2fc2452c01d003206523f3c4ab061d1d366928a408db71d3452045b3949228945344491949e12ac1f9418b895e128c5e840f58952126c0c5407d9b66288c14a82931cb62894146833b06820d0c3e28a41012608544a38ba3179e146c07a87e70922150412f8c570d5e290414a82931cb6289403e808187ee1eb4686407d86820cec1468a410fce396c04989470a3612442a08c5701ea205c6d98295052628941a18a450d8a16cc2ce859b114a22dc14c82bb0fbe34fc5a0808106b201f436d8cf08b6736cc52286c5092203d440a88131cb6290410a809314460a541498a250f8a16cc52580b30fbe325415d8a431712243429887590ea22e141d88a4d180a293a357c8db0b0e232c2d98845109e292c54086af0a3e14c417282bb09e234fc2f68359148a1cd466c4c5784be1e643cb8b49149d124607a88151026396c19d8a4101260d0c10a8bcf174636cc51182950526289419b834111ee23f444b88ab1162315c3d683f7092207fc5218a450d8a37a448684f10ea22e141d88a4f149a301451644918f5a0fdc511849098af22c444b88fd01ea) (ReplayFast.packedGroup 6 0x36d2159c2b514ca13fc54382258be614ba108ca450336081c16186ab06d60a3401487430422137c1c980cd068a23b428281130e8e073a108c049051a109a0e7c36b1482024c02a894682270b0c1b58091034a0b6c1ac85b11482044c45e88b7066a277a024cc6114820dac049894700aa146c21e8a43087610fc0e786ab033636d429f858711b618fc28285591a2a3b1c3dd8048839f00a4520836b0126251c02a8c39087a290c1468a4b148a2f744698841039e037423184850b9d073e53c82d705b212146da40358bca090c14c4029949e00a401a40498b322912014ca4f04ba115c1c387d307ea00a4326804905161d54048811394820de410a8bb9005d01265248a4f04ba0e1c1fa80290c9a115c24c8a4106f20144049804914821f141468a2318d22d7a024c2b300920afc07e8211044a3bda02dc38708ae09e47254029949e115c1c387d3148200a4145805b014708545dc82a707cd016e5248587149e3bd4014805794461f1452088db0b8d00a65278a4100520dfc72d4029949e115c12e8387093200a402b83251ded015e5278457070e10bc77a808b14820de4527825d09560c645d08bf10052115c1c384990fa610f45358a43022a016c7658a49148a1ccc02b8a4914820de457080c902020864382405780ae292202dca4300b6236c5208a4f17462ee4162884080b729242c3868280af288c633402994820de40458a4f095609741c383f508ae1f4c6768113039e084407e802900ae29041bc8ced0226022c10880fd00520324527825d070e0fd422b87d306420efc5d0805b0506028c2178a4b05c60e1c21e83bd148629144f789530f023b2c1e68a48877f0c8452580c9149e09741c383f508ae1f4c217843d077e290c45180a912a6291202bcbf10632029c5d0805706b22db41418a4b014610bc21e83bd1486234c4ae88411d9629247698a449def29ac2174ef5949e0a3401a4ef388ae10921bbc20313e6082c1bb87309de30df41b588c89ddf0e3c2184d038fbe29fa579ca4102162bca445ca4f0f46222c6814ba5974a32342b78a9d1b313bae6548eea9ddb35b4775cd2b103732f459f46fd948611241ec46f395d61bcc37e881b14b53ba62c38c669dcf32344ff8b1c87eb293c22b83f4906303246da45c79182171c4184ee59d062bda771cd99167d0f8e02c83e290ff23dc423887e9d9323dc7644cfb8f8a09e447b8180963f141446d87f28e9f0df41b7874e963b2c7c646856f153a35fa3b5c38318f215bc7598c5f1afd11d65218c5d0d5211d237ccb1d19f51bc66d58e8319f5193e364864e866b282c19a46258de207440ee86f914b618943b54b2d87062cb26d2cda51661323e6d28c8e90a336944284ee19b46323a5c9cb931b211d2e3a5882c9dbb1d2c6c8449d99ba1272695ccdd1a552c5e58b8cb49db32c5c65b480b962e202a533ca6719693a0e5338cb69b57299c4054ad995b21b4a6c2cad90e1d2f8656c8cb2974b2e945f04b1f963e2f82674c15b1db90236006808c96472c8c6d5472f8c7e1d44397872a9867248c76c4bdb887630ca0ccc8450331066e146819a862b211418a4acf858633a210fc21f159d222e6c28a4e8837106c52747bb829e3a0a1a9c3531491094e0aa8252804b030c14280248563116c15840c5818a2f6a2c1c7bb0b051fae0ab888a8fd31fac3f486669dbf2d1c1be86da959b1ee45664edd94ca18343384b6396c60c4267dc82719f53afe142827f1449347675f8ce71dba32dc67dcc9f19f50e0e58f838285af0b5c48046bf821201fc07543dd9a3a229435f83dc9dbb202c65b88269db7239c27d8dfc9d9b29142a78b68892b1254766466f8cde290a76cc61f0835266e2ae8a5b1336203276bc63f1dab25645214ed3949627bc27683cc8e172eb4446870b0d613b465d984e4986710fc21e8c330ae13b3e27889d09d9b11bc535842c9d3717cc2f689f099d30d3c6744d47948201646a34bbb8d361a6428d8e9a85db1cf417642d1871e077a042c079010a0b440d28bba9d97290405682150c35194e3e28281118d149e52080ad16e50f365218a650c7e1ccc1e282b50a06149c329812f087e0f320c0c18110053b263dc89ae9d8f14140de4cfd8192161c29b47cb9a9633f455887ca9d8b069c72d4ec384962a5a760ca4b10662a8247cc4f10a1a268c28888f89d7f299c75ec38317493aee5a18a789d73152429f4eb78e8e256258ac58716dd12166228b1509092a8e512838d050516de55185b69bb70fdc39981f29117057c60e44a79bb2222c6ed437f842a115c1bf84a70e610236512808c9bcf113c6f34ead94963ab40154eb5821601440834ead8496192a685ca4b1a161db218acbf710723ab4540419997ee20e418a83211495036e06d81989d6731c43548d4e993f2bdc67942b18a360ac42a044039482100420184e506de04145a78c9e841f083c6a94629949a0e1c3144eb191b6177a359c6b30e1d3ab618e8a4a9d57291c045806103893aa625787789687026452643f996860fe2752c79b191138e63ce89a317e931a64228831974231a2416c82d10622ac46c74e1988c239fa6d6c3790126096471c4d99974a10826b0ca391a55353e63c8c8c9a53235c2c08d6099ef34a4523423d84fe08f2674c07d1201193e15d85230eba0a0c521812f0c9d3396505883313c1337e0638bdd1489)) (q (ReplayFast.packedGroup 6 0x361c04c8a2304262d1c0c28bcc8d23291c34846db949a10f421640a79b0e29343dc8a470d8a29045118213013222cc5a1802f0db62d7c6c38a4d0f72291c10386c5090a01f416186c70a0a236c05384268db729343dc8a23148610f45af869180fa109a300c07d006d17ce4278a2319861a42293ca230d8a3b7c3dc86db17223ae449186010be62c62053c733149610fc5ed852704960b9405346918b0e1b14427884d0a62249c348833d8c8a0cf236dc5870f72100e39986c511b6208c63386910f750f8e04783e2861310ec21f8e00847310ec21f8117887a08e2044ca430132290462c807f8436387403f8c8b053901fe5208089022e0402010ca4b1482024c1f9810f0db60c8403f83090afa0d7c0104401948208842014329870e12ac12b840106512c5e405882719522c5a2f3c659094e294c28188170bcd19ee6b78d830b3e19ea1fcc29d04ae0fe2700c8d31c0138364c587a4977b35dc5de4dd7860a2c62412ca4d087a20926e0cc5b1652369e4468da59aa207623eecdc90fba0a246e84d8b9b92216c42b8dd10b9236dc5c942899dc20a246474d51980617cc600459d997a360c6e48a6b167e35dc2ce8d8b191e37443ee40c19482024c1b780c099573a7419342479d0a091a58cc4f119560ad220ccb191c9a393c6ef8979083218c262cca41009e046462c4d239b06367463442e18e1a0b8216ec2d905ba305a67dce111b8133b6286880906fa3542672c5f30b6d2e9e6bc8ba68753167c1d447eb99a61fac6684c97949613ac37b4c698b3e35aa5d5c325163120d63ce8cfa8def151c41a876e8b5f2eac2d746778dee183433b4c67944614c44604c65941630aa62cca41043602640824c3189be3112606c6c50d221cd42c38a230d121caa411c8db14463ac42f0882297ff31e47734231843a08c2535ccbd14d52f8e1c78bc8979b0df451f4b4d9a7a2d325ddcd4b191d2ac62c38ab092bb292c419895c9563288c5584b4d997a33145a6849c87bb316c1ee8eea972735dc5c946b99a7a1ae45f04a6b9a7a29aa5d9cd3d1ad92e665208089175603f25c9cb93057d2dce65e8cc5148e1b5c24e83dd169b32a459f4b4386fa0dbc57745938b26149a363c28106962262182c5ed0d8d029e28f830480bf291c0458cd700be029a59dce0d168d2cde5f68b1d195232c46628a4514822cdc6b88acd911a0762558c84509fd29e67748a4894ef2ffc5d485f11a0d29ae6628eea947704bc33745c1905e170236eca41148e021c36e48ed84920a6a182c30514ee0bfc1ac88ed0e6a16c251bc013001e3ada4aecd23149522de10c81c49147290c21e8bb28ed70df447b8b710cad1c363e2837d067622fa382cd771db91b766068a748c730b1c31c45f98bda15242d745d7887a2b422e3ca3b1481166652187331bd1163e21f8dce8ab3291c0d38a411b4e08541b78eaa8a4f3b1c2eb44ff91b62b3224ccd790dfd118e72d8a47107e292c1fdc20714990f361648c58877f01bc036816e877b29240568a3686ff36141bbcb3f175a1b6210fc4a9043d0db64d18cac865311641fd4039948610f401c43259b922cea18cc48105122142187cba505fb3acc62f42e984ba12ac1bc8c6485b731c43b542bf9ad63694144cab11b15091e6c28cc0842329041b98b72805f2904049802e80572d0c0148a45005607be0c781a3153e06940d384851496044e5b68085948201541f3402b8b0e021426f8ed5022600ac525808509be20e45118715005217445228c17094627bc76b87331686019e52083790126085403880fb005e29d46fd81c50a36019c5dd8693053a1a9438682eb183a375c53241138056292c04284611b62290c21e8be2810b29140158a4b188a0e3c25189ef168600a4024ca230d8a044c67283df14820124765837901260854038829d021e09541878b4d0eb60ca45e683768057161c014802b148a1b14103848514462d0c52083790126085407d802f14ea146c02a819703de137c442892309e6290c29882b9010a22cc5b68ecb0eb604a473980dd053a091c17e41ef968629041bc8215012603ec28d8029148a081c0cb86c51852073c522820700521b142898a4106f208545a181e1812603ec02a8a75144612a424d88ef134e301461889e90b4e191c22380b314861b7436f820f0e5633643ad8759023a08042c785f8839f0de455982a3055200da0cbc6490a69044e51188390b0e1c52042c587144614fc46d85431731012652083790a4d00ae52281e10056066c146828905863aec5a18a230422290c2c382070d5600a444282bf00921b1439a87db039e0d1c1a688ed0586290c1b5801301220b6c042811305d2141c540831300ee1d7c12a849b032d073e0e78a250e8e3b5c0f741e180560a3414482c31d760d1c1a6836b1446081c01482111486221415f81fb148a1f6c0f0809105b60ba4189849b1bce29620f0c2111486291414481e103c60dac5a1802b0586288c1038029110a29040e78bcf07ce024c19a8b6d0e8e146c4ef82bb1dae3a82015ca45051a0a2452588d710720844521888500921b144f78aa11446275c0158eee85130a2464b8a40858b2914525854f13de140427d8cf08513290452281a50346031c0e787471b6a2db47618288842301241088626857f12a410b845d06d908461c88393019a0e3c26f8211149629040e78a45188a) (ReplayFast.packedGroup 6 0x349a6e5cbc70aed37065eb8dc11dd9117e22f86d91dd9341e5258db91ad6341a359cca91b9231445d58ecd064e1acc6604d07949e38fc2bc8a3a94c71ee446d8e1d0596024c10a84ab188637bc67b8a62980f29240648c0696a32d445118d069b8f22ec45788f896a3291c5248b51149a081c6d5c8db1a992d465238a49148a29341038a491496153c4738a4113662a2406483f71a1e2d426a6c8411485104e66084b1082515b62b682b488bf3bb435484b118be117a683ca7919e229341c78489148d33c63dc8a4b158a2a366898a4694f329e45588d6694f329146b3873514f22a345238ce989461562672ccc1064e06e25a8c3f71496153c473883913de3b6c67846b391ce2f5c359837f163b300c600860d1d350ed66e485c907691b666018c01175a17b436c47d195b22f1a2b2c5430ac906e63e881b895b3172467c47958b922162166c2cd06960d123a0cd79174e2b621b2c7c512f90a9e1b282a68b27290c28285928a8b0d7c3a08d06806b151401a45f7963a32c45eb8cc518b634ac3f585f6862b095418a43e39482086c05f83e2810b030c042478d94ce1c1a2eccc0318021ac42fa85d884e72eac2bb414f829e05342c2871c84cb09cc5a88264868f16143c642a7868e0d12028ca4100a2046471d42a5854e0a9407d478d8b0213ca2a2c5810a890996527879504ca1e32665cc7119c90dfe6388a4318be36641bf4ad995b2332a1bfcb3f15760dfa672ca4318ba1aa47714ce3974e36f2665cdc90fba1c8445a4c8b948208540638bce98b32f1c7168859175e2c6c2bb44199c5a29346e487dd0e4237345e38bb7116a10642bb4c49911a2c9a1bfcbd706fe2cfa619c2c30d8d298e5dc820886ff28146c2837f1003057435846b795a210dc6a645f78d6236122bbce2d149a38c44008a630d6e1ae42bb8d88822b024c1138369174600bc08a8d40844b1a9411245d98bee17625f3c8db17c30b2c1044b078b922c1a187cebd061d2cee6dc8a4b124e2cea5edced915ed2ef614183cd19952cee69185bf147737242e48a3a916738fc5278a4d1c5a15e44594a919b3a2a42031cd831ade32042198b3a80bf153c4b5405d80ba018c02f4b7f83fa08325bdca49034629a259dcd771b161f7445a4b37812e0f4a51dc85714752cd66e68cf909aa2c6c45948239ade37242198d7715b20c643ee87211045117e22f8c5a896f2c54196cb35148d0bd619682f5096d2cd652481a715092b662cf8ee09523167c240481d81a603742be46f38de620745754a3b976e2b62108ca41015e08421e7ca9114760f3a596c43b07a92c56558802090472c6c4114b0790b233e445a4453963a27fc2294ad9937a208a53bc6b91b1115de2bb8a5d91261f542bc8e3c8e5338c439449279b06167c425482391122f1c36d8cc7035e395441148ed937a22d65db8bc71167222466386db1caa3624411c6b70d71202e59a888e90032cd472347d596fe223a394cb7f1c8d1c866e8885a8e1b37446f247079b56209a37bc80b104d1b6e74387068d733a1c3944277917e09dc46043f987f2293a348ca0d19d919de5548cfa8c033a9414c42c595920b122fec15f19d1004600880c08a4f2c7435c44958cee2912248c6f71495023605f808c88bf117c56c448f9866293a22fcba517c1114e5968c8c8873112447644339ade2ef2200c8d716290d7e6e585eb14ed02262808ce48043008445a808914961b145278021090a2f9a044ca4d00420d7c6c38a4701661d1c04c874d07260e440608a4f056e00ac04483b386fa1ee42fe8a230b4e14c4400829911921f543cc857286bf00845118d87148e022452085870722026416ec53f0f72236c1ac8e1d059602343a68746811302246c38a470166288c2c38021149a087e52080ad0426290c0ff8ab907220e4c3a38e09176a1d3401d8ed10e1a0ecc6e340f59aa22cda044ca4d11b6291c52080931b0e036c10987351446087c5218587149e008426f809915720e4416587b91c3a29cc017874d0e8e28943d581f9041e0cd41ac820113be14ac2da8507023a022406cc657062a126c07a8a5908de036210fcd87148e084c511802101cf11f41d283a708f611e42c38a410ab22ee40498cf70411036607380d884131ee446d88c316762e2c28f418b900a2c1c404413b80a63a62070c43308a210b2053cc15053100862c38a231b0e291c10986c5149a026405380211496062c3dc80e11b0e29343dc86c5148e288c0108a4b1482036c10980930132029c0878485034e1d6c74f81fd1b0e291c0d38a4d158a0b7424a40e1949e0fcc5bc87cd0802338a06dc45f043d035621c848f06be39d2010ca471482029c5678d870426293404c8af30eae00845268d87148e29040538acf0132288c11c8ba1109e213406d85f311fe181c411875714823b7c08680df01c203542168a5d0e4215f206dca4d1b0e291c0158a23014e084c04c8af314822b3c11c8ba10f72024c0878a43114610f41048c0d0a3e365c67d80f501b63b7a010ca4f16f6124422c84ab028a04ec10f84530212008211cc8db0839029e36283df148e29346c382130132029c527845914c2312411c8dce814f29345238d870056026460680a7109e213436d85f311fe181c300845b10461a442934601949a361c5238601047210b2411c43f087a2e7236dca4d148610f434886db148e))) (q (q (ReplayFast.packedGroup 6 0x343462687d70315089628284f1044a1eca3f3cc8b06de031c16187b90fe6205c278855305ca1c8c6818c6d0a3e137c5278d5b1a1a187475441138fce044c5228a4318161f9c52281131486291c4a9805114921984476ca9f010a289415e8d188fcf1f9c0898a45149a31ec61889588fcf29245238051153e02140d28eb7149902160428a408f63317c5f68bd718e20dfc2db8d58822729345258a451482291c6c386ab00a22a7c0d181a51772044a080cdc90b9226f2028ca4500a2288c2c381011482293436287250132236c52382150f621ee455887570b12160c6338a4b06fa2f340498a631876146c3598a4f0112268c223860316311ec652280511446161c36287250d2b00ac526410180a2161c5118a450d8a1c94526809911b6291c0808ab100a1040601587b916e229041b789a107be29040108a470bba293c4d181008463215c59a410186de031c10a86b3058604046458089066a2c6417286950a3e343411846b3860a0402314ccbd00c2331462d84b1197a01846628c71195237022eec4ab018e33dc6364577997a2f5c62f8ba5196233145238a4318b635842fb8b210a8b0564566449d97ae2e946588cc50dae12746d38d8481eb2fb465e8bd71b3232a459f8a4701ea2c8a028ca4500a2132e4228a470993301c34183c1993a2902030c30f15e1014646d8a49148e01443dc8a41042a024c0308b11142e0f044d180fd07822d440308e5d143a285c5888a471492290410a80510f72167c6c18dc911b629346738d6f1d7a301c64e802d019e30bc6f581f5195238f418788f107ee299c37c8af7109633cc64084810c46172442b84c918be254c2a28db90cf626f471688b48993360c5eb8ebd1952299c673830f1ade2bdc6798c8119620fdc6388bed0f72372446d8a491b32117c6bb84330fba15dc6288bab0a9e20fc1c483271a1e30242db81d9197a1aca07eca430e86141432085a70aca15a462684f3053220fc3cc8a4b04a603f44d187b90f32094c46d8a430e8614142b28641019222b426585410c52154a07ecb911d8e154c2ee84cb0fae0b9430e837d11e2202428d80fd023217d4264851f0b2a095c3f346298a3617e408240cf97861ee446d8a49042a33f4617837d14d202fc061874715c60fdc06d809314fe333c5dc80cf0c52188e52582c50a9e2daa1e0cb511cba2fb452080510b3e360c5238dc9149a339c6b78bd71d7a293c71f8579078231c41878e830e0e33d4425802d148631746cc8e2d0a4e1a746798c810902188c028859f1b06339c6b78bd71d7a29345238a4116a201841e0830f1d061c1c67a884b17da293c0168a4318ba31c46cc85270d3a33cc64084811c5a1aa42bc8e3f1cba22f46f580630251188e4a98a4b1b72172464e867b10ae37ac476402d870e292410a87b911b6301c64e8a7f0a6e0e34617802d017e2ee41be80cf0f610f065278387095629246f88a6916f2373c5dc83c1160501865238a41012601443dc88db14920184311882394861d0c2828565134619042d38531053231345a18c630f32268461d8253101217e43eb85528dbb17e461d462380c2291c5248a41042a2fb402887b911b629345a883f90b5e387416586dd18e20c3c64e8deb158a188c05f80c31c5a39743d88e3d195217246e48d830b3e339c6b78bd71d7a3a0c3838cf5109636e42df885715ee32c4679867b137a28ec2bb8e4d1c9e31444bc897708661ac4594845e8f6337bc55146dd96a201445238a491482085403083f911b616bc16587b91c3a29340498bc301b6188c05f80c30e8e333c5dc8ae30c5308040fd8a7f01c202945f2462391b61ee446082cb148238744d18a49012608540f989a1187600bc1fb8089062a0cd458c82e50c3a082428f84ab1a1a1de42c889bb139e270a2dbcbed14822294624445f97ae117a08aca41042a04521fcc8db1492292c2a7883913de318c4e481f30712342218ac5490bda16d2151c83f1a4d01865238a410126292410a8bed00a21ee446d8a4d19ce2d4452784ab0546290c1c38dab193a37ac2db8c711c0a11645308061148e2904524831480c338741658b9100c233341fc45b79b06167c6b78bd71d7a11d4741870719ea212c5218e5d149e38b43548c5d0af238fc6cc85270d3a33cc640882302510a8e5238a4f14821ee446d8a4d071a10f415183e387c616be6038a4687c738741658def197d0a8e52484ab1482024c10a87b911b6292c54b854f1072092c6858b4318c618a43118c3b005e07cc14e83f7058a16ba028ca471b9229346738a4916a235bc5eb8ebd0546290c62e87430a322e94741870719ea00a45208bed00a2287472e86a91c5a0c544a98b91149636e41af85c905d21aac71e8c9d1bd616dc6a383e301862ee43a387b117a916de6388d990a4e1a74679874b0b7e215c45a89bd172604a66548eec80a32d445268a470546290c0148a4101260de4524821511b61d0c28285650b4e1794028809306f208540648585068e00bc2988e1113be12bc36e405192a63b1c2d88a4b06b232742f0871d133a0a645d083c509ee0adc5c182b516da1d1c61a812900a10c5610a8cfc8547291c52681999c762902028c8db09f6053c2db831500a20a745cc819905460aa42154ae99b323bb236ec37919ee1b745748ab29c77256451b8391197d15de5e384dd0aed38465258a970ef6) (ReplayFast.packedGroup 6 0xdf42e48a47197a2f6c5b88c3b005e2ccc65489a10d6602240ec884b196216fc66288570dae19ec0808bc709ba22cc1b2c9a316310d7e52280350226268c02882ed83d629045b88c3906de26840448dd6851301445278a47082500d60288a49006a09f60d38a46848f198468c423791b6158a062c4ab0126014c5de403580a2031401a8a45031e08dc5218953048e09ce1a38c64848f014411b80c511ce29142a789ef006a290c2828743031e0d8c2cb8a4d12d6293c1c381130a7108de0288a49148e06940d180c5006a20cc522818f14f608dc5248051148e06940d18a9f018a00d44198a4513de153c4738113031e1ee447b83750fbe158c2c58a1d142e0fdc11586e716d22934339812f0e4610f41c38791141a3b2461f897b09da189428385050fc20f4c1ec84050d6908de5278c650c42018e3ef834716f900d652280c5006a290c4a9866100c620fc68c4063822629240628035148629144a98a4d148203245238051031e27bc2a7896b11ce1d0c28283630b2e018c27880931bd60dbc03e88b10f720c244d089ab100d018e2cf8d8319ce35bc75e84751d061c1c67a884b19522bdc6798c81090232c471686a918ba39745278e3f070e15e411b806318e22ba201aca41149a10f4716827d0226167c6c18ce71ade2f5c75e8a4900a2291c654878d19ea212c53381a50346397452280c513de153c0c788391392287450b803518be09cc5d28e3d15ee33cc640848105da37ac5f68cbd0aee35dc2198063051210647268e4f06be36fc4bb84171806091c19342ed942e28743dc8093018e0dbc3ef88af1342188428685130a1d09ce0628a4704fa00d45208a4d087a38b4089859f1b06339c6b78ebd19521e3467a884b14ce39746e48a4515a2275403e830f1bd62bdc5f68cf31902120465e8577044a35dc2198d8b064e1f745db8da104e500d652289ef0a9e01440c785050e8619042d3865d006909f6089859f1b06339c6b78bd71d7a29240288a4719521e3467a884b14ce06940d18e5d148a03144f7854f11ce063c5278e3f149a38b44ea83870af231c418787b91a062bdc6588deb19e62fb4640848100c6117c6cc8b2918be300c600896b1d3508de526858f06ca11a2062ca4902262914028818f149636e40628deb11b61ee45208bed08da08dc2b1884511ee1e740ba8a1d142e397434185ab09e6032428989a316c215cc28d8813102220545498d5f0ce615746ae8a47153e041465485f504fa14142d3857b0bf232241768ec90fae1a142fe427d9c5a044c2cf8d8319ce35bc5eb8ebd0f1a33d442585bf14ce32f462a8cf30cf61e545db8a4518be15dc6c28433198236f41938ad90372372a11bcdb90226167c6c18ce71ade3af4654878d19ea212c2df8a67149617246e4846d018a2fb43dc88db1bd6291428a8a4b0b9237246dc81130b3e360c6738d6f17ae3af4654878d19ea212c2df885714ce03145f68a411bd6291472e8a4d1c5a154c72e8a4908da044c4d18db90b3e360c6738d6f17ae3af40288a4719521e3467a884b0b7e299c0d18a4b0b9237240628bed14821ee446d8deb148a063c28287430a3215a432085a70aca13cc2988cbd189a0a642898237057a1e3c1298a251772185462a8cf30cf6040462c8dcd1b7a10cc62d8cc519620c3c229874d1aba09f45a1455398be2e9457b8cb119e619ec0808c591b9a36f4219845f1b322c846388bad111a27546a085528a2b290c62e84750a0a1d0c32085a715ee159472e84f30a6233cc14c867b0f1e040462c8dcd1b7a10cc65e85f684fb09f428a45539c7a22d2236c113018a2fb43dc88db1bd636e45258ce70b3e360c5228d6f17ae3af45278e3f08da211447b8e5d0d0616ac2c28ca914ce1e3467a884b0b7e293471685790aa603140898a4f148a291c52685791c5a36e42cf8d8319ce35bc75e8ca90f1a33d442585bf14ce397471f8bed148237ac52589d5061e2bdc679867b160e36f431484328aa7290c62e84750a0a1d0c3548af7196233cc33d8b071b7a10cc7768d99164231c46018c011aa2163c2f685528a7323dc3dc89af09e2386c58f446d949603146dc8ce70b923724089859f1b0635bc75e8ca90f1a33d442585bf10ae299c71f8a4f1bd639745268e2d0af222d4080867b19e62bdc18789d508e90316524811300a2031452080c708da293c5238a9f01a323dc068446d822611b45248a41018a01445268387148e068c0d287df11ee1ee44ca88db1486141452287430aca190402881a3034a1f7c0638c390bf214e42a9446d9492290406380c5022601445238a9f11ee0a9c5238a4900a2104e0d181a50fbe0dd65688a7a854f293c068c24f0a36171a062cdb91496339c52481130b3e360c52280511ade3af46e485c9058603445218c5f174a3a0c3838cf5109616fc52080c706de397450a8a47034606942e78ca90fbe080457b82a719e619ec062823181260dbc1ba86b6818b38f45268e2d1a061d1c0628413046236f4219857717d9104e1138d41095237e2112cbed06fe31c462f8a4317ae1ec46a8841281a3292c1618a490226291402885050e86291c54f81a3034a2904063836f11b6024c3dc89a10fbe15943208a4d1916171c61c85f90fce10fc4d58225087e069432a80d10a72061452785a708da0a642788c570315089611282e5078a31b428f863d149e)) (q (ReplayFast.packedGroup 6 0x24c31c89ef0a9e00d42228dc900c2317c37e8d99023e36ec0ce8d610c6206846918d8d137a052c5db8bc70292331c5fe8a5d15961c8a319c25f045618ca32dca450a9e196a3c7cd551126180c6c4862b8d7218ac7168a508ed729146c380611482291431c89ef0ed60a8e46b8839083a16141a382a28def1bdc35c476b80c21d0666f883913911c8e301862914ed1be632086f88c73291431c8d868def331c3144639948e128c37b81a7149a18e452588d7148a153c52381a7094627bc41c826d0eda1d0c3208a41012608540e284950cba1be603084631c291bde5228d870e461bdc52582c7148e069c52186f916e2161c2518035006711145118a41042a33dc019820886ff32f46548bed06fe0c3c4cb8c5f148631c45228d71096203d2391ca4709461bdc390ca4b058e1562019c2150ec207941be876b006637e414e46f98dee292c5238a4907f51bde37b8a450a9e1cd446b85871a1e1d4c4f786c519aa29044f7854f11ae00d41dfc83904da361c619875682930efc0a446f7948a153c46b8a47006a29240d38a4d172e0e3c41c89ef1d5a0e0237aced90ded0e0e1c18ed88de32ecc77546db99521e3235bc8f71c711ad610a80848d3b161423445b780c2254c4508d188a4f2c9c2db85268d0b18f46e6465d91ae16047038d288cab316c69c463d9b06338a31dc6f512e618ea030c0611481175e2e485d687070b6c1c18bfe8c57395c5f946299caa2fca301ce5d0db517f624087208bf316fc39045f78902215a2f6c48110b1175e42888588b8f34f434e45978f96323a2c9cd4b1b7d163e63f8a408a73161c603401183460e32007c00f002111d600a808c87ff0ffc49341298df2249a030c0610252291c5268ec5172d04a652588d708ea01845238a4f006a29346a68399025209fc60d452d8bde14ba23aca451496100401a8113907227bc3f28a1280c329140898a2300c200d42c382870d8a14b45e48a4c822729145208061149e163c52184750226198401a8a4d0876291c3a188d70a7214142b245399492085401a8cc3190e03242c941138a7211d472e8deb17ae163c62e8ba5148629046c18ce71c7e293c01a8ebd149636e43548a47197a3b943788cf3124e16fc5268e2d0af2117c6388d9914d6348c5838dbd174e32a46658cc10fd632840894593949214dc75f8ad088eb2934527803508e9163e52780350b1729245208ad304fe0a14523821501e228945dc8143067d149e6d28cc088d313e44a84061948e293c0308a410a4e00d452687570b1611a403088d71081162e5218ad304fe04a22bbcbb91b69149e01a8515949a11d6140846d88762b42234ce5b149e291c2558a41012629341c38035087608540398cbd1866018402d87571952339c6c18e5d0af238b46f582411c7e2f5c75e845f025231c41878a4318ba332c5ed8d990de21aa46798a6b124e3674234874119821fac0894061806a290452580611446339c52485390b9236e46e48e3f149e3af41208c331bd639745268e2d0af2117c6548c71061e299c57b8cb10df233cc49385bf10ae22d44de8d23148e04a45218c5d0d522ba2094ca4915a603c414280bf154503c656982851b6901865228d870a7229045258e3f149e00d45eb8ebd186637ac030802118e20c3c741870717b62fb40948035148e024c10a8c43186603c41be85888253290c62e86a91b32149c5b98a4d1c5a15e472e80f508d901ce523813d00e62cdc3934061806a29045258c331bd614e471f8a4f1d7a339c5268e2d0af232a4533878d197a39740948e5d197a3af401a8a4f14962904654878d14ce29342bc8e2d19ce30cc6f585391c7e11d472e80351496293c1208a41148e024c10a8c4317721aa45f680f100c236d223acc5f174a2bdc6588cf3198a11b46b08d990a2a31c2094c47515ee32c46798cc508da34ac28a8cca81e329341208bb9042a00bc2bb83cd104901865eb8ebd006a292c5208ca914ce339c6198deb0a72030c74c813b01e231c4187806118022ca457b86f919e604a22bbc2850bad154e061813a8a73293c01a805b1499112652684490c551456527803508be2932236c3ff167511a66c18a9088bf11641c38380825338fc5278a4d1c5a15e459d812886bf1d0c28288db0ac90a260d181a51a05044e5f6870b164d01466dc867a806b0144558803480a30144089835f08bd044e089859f1b0635bc75e8a45006a00841878e830e0e0a2452186a918e231746cc8d3d0d3a2ccc4258e2d149a160c6f5875711b6161c3dc8a23169a36e472e8c67190216fc2d38d0686bf291c01a8a450512166446d85870f720d7c6c3445f949a293c1c38a47006a29141448a430c7e1cd446d85870f7201f4714859285130a24028c05107b33b145234289806a291439a8051031e0a242028a451b0e291401a828907b2104c526843d148e0b942c18051031e161c0d181a511b6106452082c30fbe322c511862108a7147c6028d5a88331ee463344138c06111a1ecc289006a291439a8051031e101452283d91b0d1016525854f13de08aa1ecca4f05120b9401a805106eb07ac0f38a4111b6291c2558c6d0126161c5118be0851329146c38ebd148a00d4010830f1d061c1c6388dc90226167c6c180511ade07ac0f38e5d06ea0a2452387b9006a236c2c3835e86eb37ac3ab858911b6161c3dc8a4b1b72) (ReplayFast.packedGroup 6 0x105c3c78e85075206e2197ca41026230cc01a4235948e04c401a8a4d049210ec522802100c20e1c35b8a41042a024c11a8a430e860cbc49084f31812150c1e883db07010cbe5228a4d070e00d421d8a47148208540498381148e01840108a0b006a0f6c1f483d51c2508d61c38a47006a10ec0308a7f085a0a1413f8234807f360c31e8d3b15b2175c01f42ef949a04c419742d19b060f740a5ca5507d903de5228a410042018407b8a4d0296290c33082d1068e34643cd8bd085a3291407b8a4d1482052c4a98a42829727bc010882f11ae052c47b8757079503de5268021006a0bbc3e2828101ee291a136c3f70e6a2a22098c13114960b445228a4111ae2104136403f976e00fa08fc11f006909b65258035148600c46088885188a291c2938a4c8263008452582d1106629144f78061141629042a7879d07ce1d0c46b84dd11ee326c13684e708d2291c7098d6901261f044d185730cf21254270813087cf290c0108a4b106627bc0a5875711ae23dc52683cb948e01840108a0b006a0f2c2938dd501862f721e5cc1b050a09fc4188652829701840108a0b19be052a168ca4514960b4452188d7004223dc41780350796194c2c086f887972934177c03517c50b461688a470042292c3dc80f685a300d41688a4c855b331c3ea8722807f22242ae4021948a361c5238021149a00d452082790d6a2a642aa8021149a1aac52086b5144a0854049803500b6092421d803f1486190452280610b4e268c1bc82b9059202fc23a807909e60a6401783e70f320cd4156879f0ef22a0465d81c90a3e0bbc04b83ca84a71ca41294021948a00846c3455d8c062f1c37b8d8889bb235c34e43ed8b3e34c2129c78f03ae38f42bc8a4c804300d45228061007e290c2d3864113461d0c52684dd08be00842a48543198613cc14c8c4d0f3214141f687e304a615b2010ca45148e00fc521864100c2169c4d18a45004200fc521874300c200d446d87b90a0a0d7c2d88299189a032415e87990fb216cc6fa880c89bb15746dc8dc90aaa172475e8ca90f1a299c01f8c5d174a2bdc5238bed148a32f4520849d07fe363401a8c331bd6018431c8a430b4e190429886a918e2332c07a8d2302022f1c26e855f149a291c52082150126155401a8387188615dc1ac8bcb059211d22bbca4d0af215542ae8db9148e32a45f68a45197a00fc62e8ebd14ce2e9457b8a41093a290c3548c7101ea348c0808dc90b921e341ff8d8d006a30cc6f58bc709ba332c3a186391c5a1f543018d890d7218a4282852b0e52339c5d7837f0d09157e71e878f175e373431e837f19ce08e651185870471157601f8a43148a1d0c2a780610aba0d1c616455d807e290c52280610b4e16da2aac03f1b5511a646b8a4500c20d1c2348a4513de153c3a18061124213cc604822b0cb9149e1c983910aed0dfe5f68ca9148a2f5c29342259aaa224c301862b035d00fe5228d87149a291c01f8a4b044a00ac18aca370d56290435a8576844b01844d18a451b0e2934523803f149600d45208093186608546f5837f1c7a236c3dc8315044a288c04c850d8b0e16245e98583179a387435985310a3614345d14225948e339c3c882248a1b104c0448b18862b1ee403089a3006a09363a185a70c8214641af84f30532313415e879907da1f64129880d03160df4478851b13422f6406480c3017e0c545c38a25103e0ad42fa81470b2a25b4126437f948e08540498035088a0184162cad304820e1c142842d046b28941f442259b72372452585c91d7a32a4533830f15ee04a46c68cf3197a291c522863906fe0894691863d020237341da8baf09ba1e3a0ebc80b0e45052e01a8281088a20e431089d8807f29043b58a45006a291c01f8a4d1446361c08fc03118223adc1c880bf1b6900fe5238a410ed629140a58757143a285c2868a4d007e047c03089a3107200d46398a4911ae024c2a78445050a09fc5128539151232fc32983f7072604ac0eb86eb06fa23c46878df707a60b9c1788147062634342c884af111625bc4ba85e914b5047e31c876b1482291c0a58757149a00fc03089a31492085450b8a1d012629144f7854f006a111460d862107260e4465f8bb9031e384c5128513095e3a64479851b1d9a1b9c08f88b90ce61a4208fc8d70a9e01846878df70abe08d43c9855d031500fe0a588d7148a153c41c89ef0eda09b4526876b14821d5c2868a4700c2268c3c8803f0e86190408f818f138e302429c8799158e343c6758554823f29143a180611346235c2a78d1b0cb62a1c28888b9115a201a01fc14b0eae29345208a491072235c6f58a47148a153c01a8e2d007e0a1413f8a250a722a246fe83f7058900fe6738ebd1952299c62f8ba515ee33cc0948cbd132e20e452289ef11ae153c1368db70a1a291c5248215006a111463a8c1b0c420e4c1c88bb9197e2f740f88a151b6a384c1fb8025007e12bc11586e711ea1bf4356811e8f23292401a8633888a154c3188c1b085a09fc0bf85b3144a02fc40f463194920e4c1c88bb90b6514365238a49042a024c01a81a195a6310c0cec28504fe15da0a5ca451b0e01844d18a4106de00d41408a47012618e43b58a4513de153c222821519be30cc06388390c42052646b89a113b21db42578c45117622bc0f8850d10060fdc5438632823f38f41878c71148e))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c06e8344806b00d4526411f976e0ab201ac035148e2c54030c061148100d625b8b1519ce00d45258db71ade060c5278e3d1c5a291c526811f150a063c654821305be28245218c5d03e23af45338ba515ee33cc33d8a411b06167c36d8cf51096080c5bf8059143a285c6f58af301b604c40dc883916fa09ca0dccdc90bf22edc1568bc7137a129c32c8a5305ea14142bd88170a2214b20c1ca4d070e116401a8a4b11a620e4523821313de2c5454287b9085a27540c782df087e290c0f88a2d183e0b944e28a47028a084c255832900ba0a745794131948235041138369169d00d601a8a40823f11845428037034606943aa40618ffa02b410d8b95034a018208ac2250e5238f42bc81d681ef167c6b78d83165e353c4cb8c5b14aa34c46f58d99178e2cfc672825280b320e4609403f9a323ac438e403580b200fc6d78a47006a024c58a8a4d077a02b45b0851b13421714183830b103901863a38b7b179500fe526803f08c2291c059806115720e4c3aa842880c32c545238061007d03866e18530818b140c297403f949a12dc01a8db9162a291c05980c5070e1d1c71e87fd00a632a404980db149a035471685c91b92086c67383bd157e2b3c62e8deb1d7a2e945338af7025233cc6c6867b176e04045e382ad1c9a393c2078415007d031658a84b7006a36e45238ca90166036c6c18a4d01aa38b42e48dc9015a339c1de8abf16f62b3c07081fd18ba2f2c6f58b2f1ade1e34533859f174a33d44258af71b1a33cc5db867b02022f1c08a8acf1bd638b46e485c9165e1e3467a8d830b3e212c6c68bb703fa293406a80db066602cc049821b018a00fc2fd8cbd01ed045671e82ad022900fe0568b45007e27ca07bc59f1b0637ac5d28bc7132e19541294061815a086c5ca8b7b034a386202cca47162a0ef452681fd0406024c527814501b602b410d838715560ff40874035806a02b458a84b700c220e44f78dc51392287450b8a4300b2319426f892102621ee42d389ef0d6e1e7447b89a3053220342a3867306c5016658a80ad04360ef425b8dc5172a27bc07b805906f2060c26f806b0a12291c257809301662acc08387550162047a0c1cb1502632524148828b0b66291a07bc4b700c220e44f78b15015a37144e48a1d142e0ef41fb821b006a290c07b84df0a12291c04984af1346169c4f788d3149a20fc3dc8631056e014c14c8bcd0a8e0d8c115867311f21a442b986250d0224fc70640f780c22c541de81fd040602b410d8dc5006a290c5238b7b01b604c42288333030a114404985a713de293441f87b90306345c208849b097603dc0ed8e0f053104c606d8093015a2c545bd80611b8a0ef40fe820307ee086c01a8a43084a0e0421687c5149a03841998131093629640874131896e20fc52688d3087e268c41c89ef1392287450b85a701ee0a642a38363045619cc18489d10d2230f4171862504962bcc344868105ce1e9465d83ce823f035c5c640f793460adc28b83cd0ced018601a8a43149e1d0c46b854f13de02b458a8dc50cc2293422f8dcf0f7210fc61a85050486260468c8bf915f900fe1b48106806b2c5455f4021807e00d413c88951482291403080f71486169c3a1803f006a2934010805b148e282c46d835f0a0a17940e48a4501ee290c1af806105de169c2f2850511b600843ed8a23148e290410a8743007e00d4526805b108a10ec13c8a0b02ae05540ac81b911b6288c5238a41042a00d401f8279026229140638373117a07b41668089023d06e60dc85850192346430082bd0f361f8c2a88d1512161c5c6da877913b201542d186df056604120e4c1c9148a03dc521835f00c20bbc2d385e50a0a236c01087db144629043a18a47006a00fc13c8a0b0262031c1b988bd193a07b416685b11c260adc36f86010fc615420e4c1b90b0a032468c86010f361ddc3f1879f0b1a0ad41bc86dc837300844228682823f01541dc40f7807e293401082ef00c2291452388850fb6288c08f8a4081eb175c07a403f806a293421d806100421e745058a45148e08d452088f7012600fc0dc87c505020a1413f8add144a288c50e8a17137209b43188bb91b2e238c5e288351006203409786f301ee271c4db8686837300fc5208a4705de00840308215046a00d4526843b148a109c4858895006e0e441c983950fb62ee451188f31b6a014c5c78507004223dc030879d091e1a3c4928c85113e159207bc68f0ef100fe5208a47149a008401a80f70f8a0a041428add1446149c010803501ee0a043e28add142e287413f8a47050a2894030879d11ee15cc4d18835046a2904422809302ea04c452682490876282c522803f068e13cc4e389b70a8614f413683d10dce222c37981c8807f008401a80f705021f1456e8a2304fe291c1428a251bd6290411a8a4d083600fc0a386eb197d03de177802100c223dc5208a47149a1e745228035065e37ac07b84df07220e4c3ed803f1772288c63a852705622a2a07bc32f1bd600840308845149a29fc01f83470d0503d65db8d310fa20ab201fcd83197a2fb45228ca9148e29045eb8ebd14ce0c3c57b8c5d093a31c452186a901ea367407b8db91a461e341ff8ccb046a38b471e8a4d00c200843ce82ef141604c43ed841b0f3e288c50e8a170c3a339c2ec837f0c7a34ec01f8ad90bae39345e38b1b04ca) (q (ReplayFast.packedGroup 6 0x190446b854f1a12292c4f7854f1936221c46b8ec10e8602b40148a4d08760e1c41c808501ca173a042ca4b0a9e29344f78e631a360f447018c2080bb29040568a47037200a4526843b010a00d43548ce718e22fb41c182db1482291c6548af719e604a410a80d5095637240568a4b107236dc6f58be918ba35fc3788d230bf2190446b854f1a122a84525854f0e8629341c389ef1cc625ac68d83d10582308c32689bd00ba2f1c1f08e3f023d03565258a41148e02b45f48a4313de1d0c32088d70a9e342452080ad17d2290c52588d71072293c47a896b0b9e037c61d837d0f7223e205ec69b0d321c4428d8bcd01e502760988a4a807304bc2ad4029805200e401dc757149500a652680391496021441c8a4711a603d401d802900b2063c36486cb0bca290405e8ef1042a30ec07b403b948e03d401c8a4b11a620e43dc803b013a293c71f8db71b92167c6c18d6f19ce3af401a8c7103061c1c67a884b17da0b6c57b8cf30cf617e405e81b9148e00ec01c8a4b010a20e446980f50f7223241be8a41042a024c62080bd13422e2c47e8dc91bd614642f389bd178e047a04ec039010a03d452582a2810b291c16f8d10807700e452580f50075014652185030d4a26b4028403981ea08dc01c405182ea290a01dc8f70f72234c41788c8807303d452380b300a2293404280990d8a03543dc89a316e2290410a811503fe10f411282bb0b4e248c30f84470c8e04bc01c803b14da1d1c32783cd07a612342388123013a147c5aa867706f6076a112c085044a1924635422581ea02143dc82038a622d7a0edc51b1a2d075e5208b7113461ee4362863f0a3224343978b890eb214c44e4874f04ee27944d0857b14b6332434c898b133e25143d241158f72290c2d388db0b0e160c63340859c5a29340288a4701ea00d46388ce714822fb405682db010a081c6548be91bd617246e4859f1ade1bd467a8d8310960e0c57b8cf3190217dc5db87b91486317435485a71afe1bc452a8bbb02022f1c08a8baf1b9a34c46dc8839107e00fa042ca471482024c10a80ad149a021453a86ab144a03de06f81f280a3291c07a8a4f0956014452080ad042a024c52683871a3e03dc2c38be681ef291c520821506a601460eb8a47149e072475e803518e2060c383859f1b0638fc2e48dc91ade37ac5218c5d0d523acc6cc85c71666212c5268e2d01ee2d3464085f7023e2f1c080875700a103de6738cf31952320437880f683af291c1fd41c9948e06ee52781b785d229020c1cbed0705047e5268e2d0af2047a0bac5031a9104c646985c081eb03d4523813103b603d4098871f149a060c0ab815b175200d45028a471c5a35bc6f58c7103ae31742cc8b2f19ce3acc76c86f519ea285c50e81751c7e29045f681c91afe32a42e386f119e61c143a5859f036e12642cb85ed023e2f1c67c859300520c9a0dbc59919ce1fac6608cbd199505d64f7860d0d42234c30e85a7141618ec52080ad042a1ee447b8d0102ea1e7441f8299036e305443f873d110206ec4cd41c98b3202b44d94131948e080c0c180f5006a1a8409887090e261c6438d81c8826300d40c18a05148e03d47168a4d1ade37ac6388ce71622285c50e8a4117da02b416d838317d232a468e8c5d15ee35fc67986f10e961c144d98225006a29040568be91366339c6388bed07060b6c6548af719e635bc5028c5d1afe1bc43828d1d0e96024c10a8a4d1c5a37240ab88d31bd6167c3dc883f026236dc6b585f9176e06ec6c18a551a6237343868bc704a62ebc5298b8b048e231a112c59f01ed080e5218a2317d20b7a0e4c971079106ee5208093054a06ec01b418381ea060c52381c903b7290c0ebcd9b161a2fa20e4c0f511a6060c41789ef0f7207243bd82471a0107264bd8ece830703d43dc818315c227320c1ca4705be06e46b7803518e22c5c6738cf5197a372452380f51c5a29346f586a91622285c50e89ef1d7a0b7c7598be91db22bdc62e8cf31b321d2c5358c370e0a04c46db8b930bf22edc5208ca91996060c2ce82d1178e37344d98253175e37846ec832b0f9e1e0465541b997d2290a0c1ca410126085416f8dc91bd6060c7658a7506f23ad40dd82a51a8204444d085e7137a2f1c1568e3d070e2fc42178d63061104c6673803518e23af47598ed915ee33cc6b786a911a61ee416f8be918ba36645358705162e33d43a58cbd0b3e37246f585c9040e17dc5db80f7107e169c0988d8319522954665859d178e094c5d78dcd0b260c9c2828d19185e33042b488f10cd103de5278e3f005215e407b8d8314a9060e52086b5015a085456d8dad09de2b940698cb881ef37245dd85fd023e2f1c080870d1b6e34ca07aca23006a291c0c18a4117da02b410a8ca906a637ac2cf8ce718e20e0c16d8af7025236e4679867b1b0635bc6408a430d5231746bf86f114aa03d450b8a1d19ce292c7168a4d040e03da07acdb9149638b45268a4f1c7e15e44d980f481ef37ac5258db918e20e0c16d8af719e619ec2cf8d6f1b06290c3548c5d1afe1bc452a8d3115b22f1c0948c810bae2edc12981b914861aa462e87b91b72292c63888f70f3a15cc4088d5f197a03da0dccdc90b9234b20c1ca471496293451181318d56290405686b51b6900d601a8a47162a003e05d8b7b150a06943ef821303e22904007858f06de) (ReplayFast.packedGroup 6 0x219a125c4610861092652481ff0ad5091e52289ed0487182c371423f9cd6264c734423d9d26075c748423b8a620a643e088be846b29144f6822d8c261b8a113c7bf11b613ec3f8422591b614143de87f0843b23944708a5a8423184c37441fd84e209ac49941bf828e02540df41f79c9a101c72741f390ba292a0edc693043a1a5a045c08b053905b6521844502d9075e4fe8a44838310d42208a5883730e9c1d28282830710dc2218a5882eb292c4318afb10c904f62f785f114b504c64b3896312c2259415a85e90c6d04be72689691c9d04ae523813d03aa0702094c91f084d048e4ab8aff12b50486321811f8c1217fa08ac96312c2296a088ca071402296a085c26f04e21fba083c6c10bfd040e2c38a23118903e636786cd053103de52186650fe6021427840f58f0e27ac49840f383ee2922075c73d0e8a296a074c091037d039616a82d30505038651e826080eb1e0c4b287b4801701ec03a4009801628d400440df801628cc00440d7801628c400440d1801628bc00440c59452002a05eca11001502764d8800a8133243c00540078f5e001a042c635000d01f6316800680e7159c003405f8a4a001a001c51d000d000600184d900010176261800880b712d4004400584ce0012028c23b000100d61168008804704840004021800a008c003401b800a006c0034011948a00440108d868023004452486c5002200a65248b3c802301445238d930052291c34a80351486169c02880290b0e1b14523801108c616645c4829907f600fe52589ef1072151c4bf876f007e0b64674403f93461e7464b886b0a22150201aca4700a2364c01f8a4700a2293c250801105b200d42ac405180521b1401f8a4b090a291c00880bb149e01440ff8a4d070e0a243ad8a4080a3291c028803f149627bc01486c50022290c2cc8733149a01f452783871496234c41c8e2911ea3802028c03f149600a40088281188a225201aca470052292c41989ef09da16642788a43002200ae05d8a4118720dbc049811111a626844ae86a5018900a65238011005600d403e8029149a013601b8a4108ba113c1b580bb0b9e07b410a8093009a0f1c02a876301ae041a026c093042a0dac0fe80bb11320d2406e849b020e0aa45a54029802202ec2e7807d17d2290c2d3803d002200a201eca4b13de20e4469883f148230e44d98bdd01ba016451682d71b8e183407240358056291c00880bb17d2290c4228a0b006a0a3452081ed042a173c4d98bdd149a00f401fc011148e00a201eca4b13de319402c8dd5124222f471482111d960a3c01e899d092221dc1dd403d851a290c5238051013a0b941e2829d1bb628941e3823e806b00ac52380110176290410a80d0805700ac41c89ef149e291c00880bb17d2290c01a88d30f7201f45208acf00732b445ee8999145a017c4f840358022293c28a402b8022291c5258029959e2902008ca47149a0044015805a80232934523807300b61b14511803900b2021401c883900b6288c03986c50b0e107446a88cd148e016425181a700222dc44d1890d0e5e08643ac8dfb0bb601cc02d86c5144601641c7802901322f2401a80731346016c31f86c5144601640d384a316e227bc2c3890d043237ec5df88b715d61f1405e8a5f14c900e6014843b0072291c525803d007e02cc070403f80b6291c52580b3005209241ae843b00e6288c0268047148200fc02d8587040e02640398a23006a169c0eb403f8ab614a409784e9088e00fc21c403980e6016c01485a70072111a026c05b007a00d45258a47040e02640398a231486169c5ab81d6807b291c52580b3040e00a4124835d0876016c5b8807313461b1451189c9009a02cc124835d0876137c1c9874711de13a401e8b9b0536146c3dc88190d2101361d7804d025e04ac023844709d210e401f8a40809b292c0148a4300b6291c399863f144601cc10386c5139227944f4843b075e04bc52187b90cde1fa435386a31a410046014843b009a016c5238b7100e61b145118387002220e402c8587010a291c0d384ab0d8a288c4868a4104320edc5ad83e907de10bc17084e88023291c1c3802900b601cc5118a4b040e0174008807300b6169c5ab8b890a610046521846b0892004202ec3870d8a01741c040859486364a026c05b1a5d0046525858706ba011c0ff8a230132004452080850d7e09ec21c87b908b6206402680e907ae0a74081825706fa29f42558b6280e7016c3ab8a4d148e292c014805b149e0e1c21d8a41015a288c10a8b710956161c0398be680b7037c02d8a4d0052291c21d824904f20d740598caf085200f414f8b9a81bf0b7c06f8a4c81cb36d42e782b707ee029a06fc029148e03ac52789a301be016c52082150126039421d824901660d7465785cf006e00f45cd87b90536146c40c80f90d2212a424d89f281d7293401480df08d90396049810e81bf00a4520827f050a36d45234085850a0d7435f84e900f603ac08583cd048900fe40c87b9134600a404287b9057a00fc5d08531047a097c1b6408585062e3415b8c4b0a621e6401f405d870e0f6c59689c880b72904056805b1486021202dca47149a0174014805b149e169c5208379042a024c62080ad1876292c3a188d70a9e037c28281f311da16ea02ec05d1486035652080ad010b2fa4523405d9482291c02e8a4b01aa))) (q (q (ReplayFast.packedGroup 6 0x159c2b5457389b2363a2b6ca4b11ce153c0f9456b82ba293c0ac879f05c5159e3c98a4e8abf1b0436182988abb02dc124455b82d22fb22aac3f70e062a222a8c25f1011010e21c80428a9b008c35e452f94ae0ff221fc8d70a9e21a221ccb2b087101be595843e80db01bc03681708983121c26044ad893e12b44ee44078a9a2c4c29743d38c7e101c21343b987a60ee22a6c85510a624ba297c85510a624c2238ca4f0ef22c4c3d1440b88e21b345bb43b988160ee2203c4451485047e48e811e8743101c5fd83a1192114b652289ed0a7514a616883488a4f16041dd45258c261e1c071c92f162624c2002c00501c60c0a28ec93315f224da24ecc5f09a62fba247c2c7093a123c52545158efa0c2a066c39b073a033226bcb5d0a6d133e4f68930817b29144f681c6813b1b2430589ed0a1224c4499809d0179119608a8a5b13ea24ca1fdc4d707f50ffe26b83fe8873119421c43a387463242203c3a119250fee1fd8406883f0fec71b436d883e0db426744db883e35f226cc41f1af513163ef84d8897f055c25f447195ea11c21e7c001079d0ea647384da86ab0e94262420583fe08141aa866c815702ac1d444f983fe08141aa8666859b2124166444f93d6244c4eb42db922a0b6a006c2811791002e006800a8813213422741f79c9a393c0fb840889df1b0430386430eb90b5e41b82d689a70f2c26944e7822a04c439f85b489c30e6c1ce828289bf1b144eb44db8a9e136a26ec5010fed136e3c389fb10d113663e288d3118d13364198a0b06fd13160a0839b0989131e522854f0e8608d2262ca4f0987282c28444bf85c6184449944bd8c161d7225dc373068912e643083fe896f04bc52744b5881e10445d844a79bbe0ff61fe86ee8387070c52343db88b2293a131c3db0551004e0098262893b20f41638a4a82e7290c0b98a7102e1032e06587de8933183c498449593da0f72204c40914b1124641c848f91ae2302246c3fb1c69122e0498aa884f71cdc4c6827a88e3178446087bf01f111b655283008817102c4b48a4e88d3097c3b343b987720b0414e44638f361e9a22fc9ed13c1113e48d84498f7a0b9a1dbc29905a20eda220c4411489111e4898a0b13c105be130816e88831b1411a43298ff20ca400382b484e71df413943cf85a20b9a17bc7c705ed098e1e78ac304c5009e3e3802687970f2c3f6443f86da1b8221cc36d098910de1e586d0883f0db4266441b86da20aa1d1c3cb083d0d9e1e583a284eb0d9c1e5827487430f2c1d0441786ce0f2c25f441586ce0f2c5924411879612e2207c3cb091505a61e58168881b03b441042ad8f8e0ab211ec7c704790ace3e382b285531f1c1544407879e21f21ffc3cf10f10ff61e78e2487f70f3c71343ef91d609ea1f6c25b06190fa652782b505c61e4c2d2437f93d60dfa1f3ca4b069e15f21f0ca470956051439343dd92260b8c49b43db9caa395c0978e3f1c850f5e52184f915bd0f561b383cb15a903ce52481ff01e506a63628a470352084c07943d392d2103452743d18e662912076c3cb01d90f3e70f81411c410f2e6128261184d0f2622b8430878b292c2a6889103e50ee64c2898305690ede3be8930875f09741b5831687530154553439f856a0bcc3c182710ff10e56522815702b6184417982330d0d05ae3fb87f90a0e05ac4c94385948626443098550868f13c41a382b4870713c415a87830ff10dfe48989d886e313c4406435583fe0d54522404194860a7444e8041121107362e981cd0c95088e11182330b210db669a878b1a6d0d863c3893a86bf0dbc520435d8c22259c49743558c26290a1a9c1ff148608141088a4486931d7414c43478f061fd2198c60b0531017e333805f0cd90bde15682a905ee0ac44d2432f9322290a195c54309650ca63f8819f0ff10c3e525878713f6192a185c50513221fc2184ca470956051413343079496153415e41c78a76071c343426585c60bca05cca4b13f6099205ac0b501720a0a0c9c93705c6064c0d9828e8387070c54a81c4817b02f452d41238246293a17cca4b0a8e27ec15e42f593f61e1c49942bd94961e1c15e42f3927224dc3c18611056909be49b826f12610bbe48a891705310b9e3be87a685af245416b42e392ca259c15a42e182820e644f689d685b71df434f42d78efe1a7a0c4c189031a147a16ac21303fe07e2169c36111d2292a168c91b123a0a62166c91b0f2e1e9a15eca4b11a6192a152ce2f1c81098e7118dff0549004e6ee8dec80170ae400980e50015041e32389170576187c305810682430aec48e86cd024108fe25e8262847b08fc11e42b3847e0aca156c2ad056508f6747823c85673a3411e426b9d1609aa158ce8904d508fe733823e855b399411f42a99cc20aa2013ce5f004d08fe3808e7b047e39c2154c4db1cf208fc7374027804e39dc11f8e6c804f009c74042a5854a1b5470542a58b7a385a130c617148905061cf8a4f123104f61a78260823f0aec08f413192c2258c09e8130824b0aec0a0812480eb0bac03a427793da246c4eb410b84de09c413b810a853f166c36183ba853711741988371098d0a4617983848387070c523428f8cca290a13dc2f9144d09de58287f484e726440eb8930847b08f474b426b847a3a52133ca470126088435e426594961e1c474885e84c3292c1aa82538f0e) (ReplayFast.packedGroup 6 0x2fc29b41db9a0a0ce20d6c4e918350616325886905860c8c3d440c58946138c23f40b98f8a109a057c5d5180502a665e8436811f073419485d280e7290c0578073018a291c5228a4108b6118421180a90f0e116452789fb02820e3c25f80b905b2128c4698d9f01260dbc04787810625031603980af0f72116452788d30f0e290c52289fb148e06140ed80c506760d0c48885c0830b290c6ca862f06fa290411081850a1502e63dc88d311ee1e744bd83708153234c3dc8d95074e0e943c38cff0c5e0df42518a41148a08845da80a913f606e427181ad16ea35945a083c4811f0b641d283a7016a1ee41b78bb51202171c55681b901720c1c0478359056a13c43b287f708ee000c2a885bc83b727ec4698787060e25ec0ed40c5884e03144c9843d06ba13c20eec98712c224e2062c42718360772057c45b148601cc5238269149e29144fd833117d602bc0398331155e03141a782cf06922902062caaf148a09a45278a4300e6291c4fd88d30f0e17fc17c830f060e0d6412182f1148102be30380af03b6293c16d89fb11a61e1c30288f70a8e0a7c12788690a2203120edcd9f148102be16d87b9020e0be418389030532181427b851705ee128c16c81db14820864057836f1ac90d2605784ba866329141348a4f148e01cc52182db1b2a041c5118d4485ef13c42c682b485e302ac17881ad03710bc61d383a5015602a4113424393f6234c3c3824305e2182c2f242f18c4e25644c9840685df136c6c74269948e01cc55e8a4504d20bbc2d18a41069e0b641b7890116ea24441788a6e85df290c0398a471b2a09a4522862f06fa290414b82c716ea0c8c1d442978b462912134c457148601cc523829708b623dc3dc878711a629144fd897b04d226ba14bca4903fe173c5f580c916f909a63dc878714460b3460c89030c061b3448e861909a1090e3138959132611141ae8328844f0e9c0dc84e317010256481834880e7234c22d80730b0e089c52289fb0b460ea42f6854f0e6a36043a98b6f059e14045238243012a234c2c38b6f0a020b3c39a854f08b61b142508ce10f7220444418b71187902565278095149e0ea42ce80c5053e0bba04ac4a3052e09a40038239053e02543dc8c3c852f1b1466a423985de112414c422f9326111421e8939126208bc194422780e608e20eec9930ff1031652784eb10de21cc30b40998b7e2cc417b40739ace234c03987c5148a168c2f68a41151a172c463837d058e2dd45234073948601cc5218a4918360e941d3829714820262039ca4500e629041d383a514922ee404cc9b3148d01ce1d489fb11a61e1c2138a7f1326089c0ee8a4f06ba1ee43fc83290132074c0398a410a9e27ec5248a8d1182231c2da80c50aaa1d241dd84e705de24e20eec427132629fc46987b903ba340454641dd9482127c2d182c70f0e234c3dc82270a9e17b41d489fb08d20f3c604823306520774039867d0a4e0cc2133ca47094606ac13346058f3a23dc08386048c2f1874238460597ea0a62268c6050eb905be0b7853a8487291436087350485119e0b48420854b38cc7218e57055208f423384d104d6009c7288e530af238ac152460d858e0ccc1894607820e0b5c5bb460396ee35ca300c6ff16a517fe4698c7715ae1dc21b6c82906d90e5e1cb836c883720a420d43a3872e106a1d0c3a319490d8e1d08ca481ff0d8c07f45a58b4a292a099c133149515ae2b58a468bfb11144c987870ae117c60a0842c897f056c25f43cf82a20f3a1d5c1410755168e2d18a4a8aab063c2aa409f80d2027a037c5f100dd02e61a780b88b83291c5208221012617042b545fb949e2c043d08a0f037d105620a806e8873336c26f4437886e10e217bc8571ba212e46f18bc71c7a293c715812f05ed16762ce85f989d60ea22fac9fb087d17c66548414893b12746514233948a184449782330dc917be0c783088bdb168c55a83a88bcf103c44645d59802046e08d85d48b8b334466981d583aa17122f1c15f02b205741f445db80de355a2ecc41f1c8916f61b785bc87db127c14184e307d916f6047830c8b53074c4344267827e099a070cab30162195c186825f01c1022e28f808a84d709ac2d445a593d616f218bc11113c1095617185a481170c5c18982550115175e67784388bab047452c42f7911212344d482f684c314043f941338f0e27ac0e640ff8dce1b941fb826080bb290404980ff020a01745a240ff948203fc5418133168908b652289fb0459171e16c8351120107ce3c381f2891f0b64247441798e2105a2e0c17d01f5090e2a789fb0485105e20b85c08b47153c2d145c599ae0a722e0c5d5157612d22dec7870c950f760ab815b0c220f72130c26102e1083652481fb041916ee28b890485630ac42d444b599322f0425a43d599322f041ea42f78bc60bda21bcbc1193210da13acbc104e9105e5e08416882b2f0464c841488232f0464c8410881f2f042074169978205a2206cc99081903b664c80ed194d16de47385070b61168e473830e8b3b293c30e89671601137e3ba843881df27b426f409f81de027c14e41378f0e31da093c137024e1da22cdca451022205c27885978a9233822cac4a90e61164e2468e448b1f1f2403740138f9e004a2c6c9a30f261f0c656457d831e2bd45424577932610a22b5c4a304cd156e2ad8bc08acf)) (q (ReplayFast.packedGroup 6 0xd761ae88170a020f5223dc8430d0511c60408900885327b40c6c4ab149e244c4d3416d94461242022ca43031a01140b640cd819a10a204ccd6f09b202621f7c73b14320fba04cce2b1b06167c6c7884b013111b6230846584f231d222dca470946303a220c9670c3a16420b0ca43132629142368160886f1ce4522855f0c2609c62a1853a82e301140c6875e8137025c04d8170816b09c405a442988ae10a20acc15d02b209941274429851a1092208cd2f18c10a3e5218505051d102652286c50d0d092614c85e504910ec630783c8868724e457389348657184c33842fb828230a45118845076102666d1809883af0bec195834303ad0cae0eb87c514462d7472c8a4511b60cac48989ed148e10245258a2303d612242088eae882f290c47f89910c262e72208cd2f0192288c520809303ae1f14461837d1d4e102651181d71d450cae52080c71a5e03245a481d783ae3182128ca430c8639220ebca45179229fc22f8250826b01ec654870f0ab6075c59c8a4509be0cac09a422994861ccc1c240858452021437643d595f21fca1e8c6131a490f3e0a3813f05060ae447f829909e6148a1d8c2e1149d0e86576828e873b20e4227434189fa0ca219dc91301dd0c06521850507090b4e16880ee849f264c313424990860c02117c2c713ad020e16889ed049d01e603c80830ec901b64c8806c84431fcc10ecaf90fed05de469822082c3290c31f8a450e66264c234861314ca19b201bc84509ea31ac4d188f70f861e740bb880f1006205c1468161043a056c01b842913261344522421d8f3a282c483861683bb13a45f141cd8b0e288447e8b46827b150c66c40f98a860a6205ac4710ff1023e2ad841680f70f5425a8a4280170e3c1cc8a4f00f60e9c23e83a5011e20e41cc8a4f028228ac005883914460e645278d45020e2912047c55d149101ee52182f71489002e1c78787028227ac1cc8a4f03ba0e9c23e83a508f602d441c822f011e1f143ef82b905ce0a6407a8a43049203e40058a1f143207343c389eb03ba0d6403d85a5148a091c470860b0279023e3dc808e827b1cb4232400b93d604f44f0800b0eca281c5008359148a091c2d2872d04390af649f893d0a8108be11782b703720e9c1d280b508fa11ec0e6422f856e06e441c89eb06b201ec15e41cd8f56291a09ec091148d023e1d383a5016a11ec41c833b069e0e3c4f5813d06a205041698787039a08bc4c8808e845f290c1698787045e10a4039433b868a0d7a19bc3a119060d8c1b38a9a86570c5c21b416b93a205aa18bc411079d0c1e1e8844085cf24541734301922a0c1a125c2790495093e4ee8b0f13ad075e127849c804329240d3804a803f008400f8194824f213c19540a1919e0c5a040cdb314460a541498e5b144a0a3419d834106861f145208093042a251c5d18bcf0a36028409381d70a82097c62b86af14820a541498e5b144a02046d98a450142396c52082950526289464a8a430739075e0508e5b067629040498343042a2f3c5d18db3066e0d0447b88fd115622c418087ad07ee075c0ff8a43148a0e766f484f108d1075e3d683f71446075a180c8b1112e23f40508c5283af205c40a88111026024c52286c512560d642a4854f09e2292c172851f06262dd418084af03ae276a093c0a10686396c5208215179e0cec0498ba31b660a541498a2506821f1422d89a30ffe293c255868b1a7e0d64511875b07ee034c29588db0b0e13ec4658a450a621b1412340a187620d0c5208e5b052a0a4c512875b07ee0cec04989470a3608545e78ba31b660a341a087c503fe080452286c511b610240ff858711b6291410080a107ee08540498a23057627dc3248531119623dc47e877304be20244d18a4f09560e740938c4f0b4510263ef8d3f05720d6468282470b0e0fdc3628a2309ba1cac3ac88db0a620a6446588f7081113762c388db1446191c4818531119623dc47e84098ee6097c20443b185021f1452188db0a0a1fcc4c8431787620c5a268c91313da0992267c595066512ee4e489d7149e050477944b39392275c527814112f901ae035854c893f29143098c090e8614b220bc4171a8512663e2845e88ef1b144f689dc86630e1c146833088e32b243fa43038f160c0a236c61313da09ba234ca450d8a29143098733017911061ac844088c7184c4f6893688bf264c21343078efa118a09bca4f134611c2099ca4b11a627ac4c8813702660c1a224c6c508bd108e2118a448817274c20544478a36200a036c613099d01a6036851e80cb019403440ab8eaa02aa211c6c50e6608d220ac9ed08290256362829905a2182c04a4415908a111a203c1c713860ad217fca4513f630541684069949601a4236806900ca0bfa1e7c55b079637ca1e4c505132219c21e2c6c309650eee71e89431c7d0dc64be8a4e86bb205c26e43498a9616a42da4339997a105217cca4b10760be2173c79905cd0cc621e83c886532644110430f81f2275a0c3c89d030d02ae055828286171ccc309866c860f1e1c4f58221065213f4168849885ef27ec4c8852485e3239c282857081eb2644304891d01e90b6e72e82a8853f1794185408f8932023a134cb9f0bad092e222824a849f134c5b241db89b235d2020c8e703b5006e00d804084872c242b640418032007402042218f0e1fc20d8ca490362) (ReplayFast.packedGroup 6 0x6e52080930d8a288c214891313da003439a88db1c3a0d7400d822f06260c8c03a839b0b2d006e52580411bed00360068a4f148e12ac1bd400d9446006c52589fb0d8a244c0f7803b0036292c6c38a47001a075c21e8587017203444e6403b94861ccc30981ab059e250409080a68037291c36289ed144606341bd8d87148e081c19d815f109e213400d87b903e6105c47f86130e66361c5238a0713da1b14024843d0b0e365c3438c0d0ce623ec01d88088037361c52386c50f7227b4489822f031a01240068a43114610f40ff8d970036147c6068cfb16e100ee4a68528801b003401d8a470d8a27b4511818d06f6361c0068587020a373c5208a471b0e30340068a230092161c0828d970f7227b4362818d012633b44f686c50b0e1cd42c4859b1022205c3fd8611039d0a2607484e8801b161c144873511b629fc52189910a0a00342d885710a861df420b42898102291a068c2d50511029e4f7883f014d013e02780d08607129439842e399862d0a08bca231182177c4268902820b10ec4c9811680ff290c0eb8a41020a01fa166c2c301022ab214fc61313da292c16183030a3a0c841dc427b8f8a109203ac793102201d2076c0ed104e32a419b41db9ade360c2cf81da83e7286c13d41cb8c2627b439a8991059e09441db4115822a0d0a0c9c1d103250106525854f11b601040f981d305c505e60ea83e082e7161c29f88db0f76150c187829e8083292c2d1854f059a010204bcdc910b6215c6e885c91b6e05e2034ca430312008c03481730a3e025c0e54119863a0752082ca41009e0464082438f9b060bbc634422f974208ba181ca4b069e0c1c1f3830286f7293c6e7838707862de21bbca2301020dda181c307060601b21bbc9ed0d8a12ca1b0c8390e2a12ea192c32507f9004e5258db90b92004a13dc8d904f50cae399899106550bf624b847e82170ad408582f284df1474137840685eb20bc2fc41059482086c0eb8104859b245c17a42bf9ada0dea145cc7906c109ae2f381d884ab0b8c2fd42238d8a288c20a41799aee088a001c1790005088e25a82be8433184c1e44003800616e20afc91308ed009e1358e5d004d056e274843080d3008c034415782ae056c0af839a826b2fb40b48ca9196233145228a41026a10e45664109834e01c2043ca41010e04242e140a38f6e028a0f7c83913c107861cc8254827b1cd409e41c5838a086448641cf948a27b405e868704460ad20cbc14112260f6c1c040fb88960dda051c77d0599019e1e882fc80af31c42064049802a015c52281ef0b0e01240a08ed501f6028c5258049028220e4511871500ae17445228c17094627bc76b8733002a019a07dc0a3149601242308db1148610f42f84049948a028c5258c45071e128c4f7801500ae0122051c58700ae244c00a8a4106f2085404980fb0a36015c5228207032e1b1461481cf148a081c02b86c50a2629041bc8215002a078202bca4f08ae0e1c3e98a4107ea0a2c0518a490b0e293c77a805707eb293c12e838707ea115c21783c287a310dc646856f153a10821bdcca90922206a1b0cc8d13fe05a20d5c99106c105660d5815881bf290c4c880de86170c2c521430188e22bda0c3c743060104461bd8b0a81bf13f41e840d78f0e234c3fc40d188b2061a004ca1f01be035c0688009022211220b4c169191a15bc54e8466881b102c63c856f1d66317c233424394961e1c4fd82430b450e5e2068396897f1134238839684eb102c13a44bd89b620b225ac4db1b21127626c882c892333742eb4337866e32d223cc337196d03b619b80ec86c70d8c65a447186c632da226c36301d901ee03d86d2889701ec387444180f632ca21bc55b09a50f2e2ad83ca82d305a42694317829a10da054c317015107ce0f98a4a87bb0b0c1ee44118882293a13dc9f904f50d6e1ad844a87a3290c39983d0872f209c64f8396881705a41e54345868a290a1eec34f08e10e86755829c873f12f43058941126d07ce4fd81f2873727b448984d1056a2be425f42e78f7221341734373948202b427285cc86e30e6423f434d93220d1a1a2c3a10cd50c3e3be829885eb182c17a42cf948605440a6899109fa3492108c373018e0b3c1a241bd85022b4a0b8ca450e8608420b0ca4117be021c73e4159948e1284328408b8282244c1b84017889a115452c401598c2032400a87b902d900565238a4b18c2236c0648a230bc2005c313899303ae0054527891303d60584251840b148a27b40ac81bd0582022c67b8a4082c331840648a23002e189c4c9816111b6178400a8a4f02e229120dec1d7148a1cd406484d10a92338416f417191b6288c0eb89130ec2032439a810713da0f7419d830f114e192427b84fb073e290405681bc82c3005c31381d7002a293c4898c1102c1022e20889ed0ec20df40b886c513ae10a45fb808a811f023c387417189460b1c0454051869a0cca011c1711485005e00b80bf1481005e5208a23002e02c40a081eb01862ee40dc802303d20142187c531061d07a62578c0e802f005c257814108f2288c028c4771489005e20881eb1482291c6078b4b004601445dc401588ae07a41cd81e9002e005473f41e983d607a45208b67170a2ee2224c9130891112e100844b098112262ef80948843156c2104383888a10aa130c4f104c20e0a1eaca390bad)))) (q (q (q (ReplayFast.packedGroup 6 0x6bc72b809e81bb360c6b785730866025a053c07b1b11025e6bb80970fba029a06cccbd04d1034e44982a4801b003402140d181820cb2065c4fd09f103065588000816f01fc05b40b982d227fc00440b7835e395404f40a789722f1c052c8890b26028603f8e551b12027e154807a8137107c4474099883e391a048c48d111d022e6e98de4810f1134413407f9d0e0ab203ece87056501ee74382b08017186c005407582820782034c161148d019622a830280bf1d0c10c405d8b02049a02dc14d01bd014e254811080370564523400d80f60f44220400b8f9a021c1be8446801309d4646400591b60982000c7350b0e000400286c514460b84427884d1206160c04a868d0e5500160028a4b0d8a293c000848500161b140028a4b13de20e42c38735152e153c46b8df70f0a343c0ba81d3056a184437140058036002400683070d8a00040a089ed144608bc6068a4f1b0e291c21480531482086c523809300d602b41d2847d197200140fc40538a1201d2006c01b0d8a288c52384291b0e084c2c38009181a00040a089ed149e01a411786131482024c363806b0eae003423e805308b623740a3805b083900366c38a47001a2904049801b0d8a288c21482130012184c60689ed0e66293c00081410a120cec503884f109a17cc47f84ef073e051c4a5894d131e1c9c0c5840903fa19fa02dc1210be5014e52380930e661b1423983a508fa04245dc81c50dc601941ac8245004a089a00dc0010036361c52380b30e8e075c3a683930722030452782b7009200241d9401b8002288c6c38a47001229042c3839103ae0b72004c01b1b0e291c05982131446290c36280010282290404989ed085208bc03580090ffa11ac141818901620c42004ca4f144600246c380010b0e006c52380b3043e317c1b38bed02d20c0465e86c5028227b41178429089a11c44138b59148202b40498213090a36e474385c91b9235bc1ee841b195237ac72e8cb10132331436b8ca1041100ee6a881348037361c523800d1482024c1098a230012161c36280010282236c00d88db148e29040498d8701b6084c39a8a230012290c2c38a4f000205040eb8ab907220b2c3dc8e1d14e600bc3a68747144a1eac0fc820f066a0d6410089df0a5616d4283811d00fe036200dc9ed085208bc03587b91c3a2acc07080b1047e0eb41d5400d802a351a004cd87148e084c511800101cd001652380b3016e084c5208af31c12024c67b80530a3e034c06e837306220bdc00240019b0e00ec3998613000227b4004845905be00345238213028a12ac1f88409148e2904579809302f100360048459144600ec0068913003600246c38a47042605140d3833f1481006e0af894308c60112004ca23007600345278c0d00fa293c01d800d010a361c52381a70d8a288c2148001058e11fc241848700120e042288a47034e084c52080ad0ad605f402e40098076291c234805b0d8a288c2148d87034e0b1c23f8a4f0b0e244c60689ed0c261ccc00689910f7207cc26887bb0a3a09cc28189610036017c1a28d250c861aec4278c6700120282042c2f7149501f60af80758676213442788ff122627b43628991073e0a645ab87ba8003000422c805b007600343dc838113da161c30989910a0a3ae446d840312be2474090810b00fa1472000ca2313da1b142c3803b0c261ccc0068d87149e30344898069148e084c214800108d2108c2a18085007619143218074810b021422f849904fe0a1419e8075144a054c15d83cf0511021602f84948003293c006803b13da303448980690b0e1ee419e80010076288c60d827f148e361c1428a250d8a10a4109815305760f3c07481ac800301d4000831680eb0b9c14c40698b0e05cc4c885051d722e44132864303660caa02dc03b0d8a016c2638a4a80b7016c1408d8706960b0c44c8a4080b701d422c805b00762644006827b0a0a291c0a28069071602040bb846901160a7a03aca4f148e01a66c3805b0076003417b8a4b01760b341af405b807626444f686c50c261ccc006850500d201d403484590076361c4be842d02ca016c06581eb0249016e0348d8712fa0a4c02d8a4680eb072c147897d0afe150c09e81b30f8a021437681d1068d01a601d899113da1b143098733001a293c48980e30efa01a400dca4f148e006a034c25103961e242a1813d03261bb202dc1450956084c22c897d085a0a5451286bd03f202440b188e30fbd01164c9842c8083292c41c85a28077290451187b91b0e00ec527858711b6291c020804517420ddc46040459482291c04986c5144610a401d8b79149e05143dc8d870b0e236c70e821b0f520c2439381eb005e027a020c145034e116a01dca431b0e2904523801b007602b416a81a5034606b201dcd871486291c00d8a410d8a288c21485870076361c5218a470036092c2228d971482024c3628a2308521ee42c38c0d034e123c67d847f00b60104049821b018e07940b68069149501063ad820f07be080418d846f070100ee0af833b090a2e8452586c70082290c2228a410126086c189803b008a0794017403b8126086c28f83350272078c04d872680371b14511842914821ee46c38587003631bc19d84851742292c1ee803b00830df45a3403b9482086c04980ad021e0b5406d8a730e9a0c4c186810d144a0c7c0c180a5084d) (ReplayFast.packedGroup 6 0x2ee402a8a3e80a3292c0288a23148a00b41b58d8703d6079c0668a4f020e0cec52385310c92036429a4051948a27b41468a4b005a063c52480b5149e244c5238509153e12bc505829b058605646f38a41018e226450a80510915036628d8a3e819b29141468a4101b2291a05aca49148a02d40668159148e05540fd85ce816b115c46d8a4513da0a34016818f108a03340ac8331084a15dc25d8141117a22ec4af8a47153e23cc08683950169017e3098743133a071c02f40a18142004e6e48012819f14bc04fcbc701c20fec0748e2b013d00b60168a41019e29142c38a230d8a1c9446d85e1148e10a460781470f72160c24440dd93da1b1451188db108a053c169810313b621ec02e40cf948200b4522858714461b143928041148e10a4558836f0586024c32b80ce81b31b14174845705f61092067ca4706de08546458cf7074102de4f3898d07dd027e7188099016e0424097807f1c7e027a029c45d00a502a652384ab012608546078c43028e0a0c15c8094812f32f45eb8c5f07a232c46628a471486010c1ea8105081e151201dcbed197a2f5c2108ca9167e291c01d80a8805b00b4522406b93221df41124065949627ac129402d8996236c5248a4701ba1ee45208215012604545888a17027a268c07e813d00ca045472e8b11148e2924520821501ba1ee42cf8d831b92236c0358ce71ade0f2c6038c9d005a033c6f581f5195238f403383f706c60e5c57b884b19e615cc24086230b92215c04b8c5f0a0a19042d385650532145204bcd8317ae0f2c654836319ce019c6b78af719e615cc65883f718e22fb43dc8dc911b62924210800d1aee10cc3ee80d90a5e0c942a7883f07120c9c6878c09023a076465e8096827b2904523806b149e05640164115948e290404980dd0f72236c52481151046019406e8a471492290410a811507f217246e487b90b5e327456288db0bc23ac46f58bed00d603a41ae813d197a298c72e8c5f1c7a32a40a1413d86ba1d0c2828ec7069a267409e41439b72360c2cf8ce71ade2f5c1e581350746212c2df885706c60f4457b8cb119e633140ed89bd01c214bc219800d04d6010a08ecbed1482229408e400d97ae003208ac159148e293c52087b911b601ac1c6804107c503760ac8a4700d6066206cc0e1025d003600686d9057d025e6548dc90a5e0c94766832702d2163a035ca4700d62114264406b8082236c52487b90b5e291c0358913149e12ac5208c9d042a024c617837d012d01ae523806500d616bc3dc859f1b06010446d8ce71ade0f2c5208c9d1bd630bc654837d11fa23c41b181350746212c08a898d1322261c72e866918be0f446588af719e615cc24080d91492085429b80c3017e024c25584e1156601141f5833e81b3036406e41159482292452382150b5e1ee446d8c9d185e0df454483f701260d740208115149e12ac04bcab304b6310c65f406b8082291c0358913037501ae5248a47180e397403280411c56339c6b78bd7079605cc6f5816d149e38f40ab812f197a29045f6821501260de4544853719520fdc0618135074601ac032804113da0b040a182bb0d920f3419a850880d704544c8824f18be0f441808cf3093a01ac25785670d621854082844b1aee163c04b406b86f2024c5248215156601ac12c8cbe822b27b413288db13da15240ae85b50bc21df42f585e9142e287408a416d948e01040db4155851a379c161836b04ba12ac22b8ad1150205542218217099d057e051884509fe16142c08c090105057646d8549021a3414604415585860ebc146831f0636060c56840dd9c56293c71e812f01b9025e30084b50632025a0a1c8db0a0205b40af413789f61fca032c0651446050a086c15502ba165a032ca4502b2291c0a189cb00ca05cc46d8d130b9501965228041148e050c524804b1382128c163817311b6344c3dc8c2f14820df44d9821503622a240498b7501860804559831b063e06e412f813700ca043209bcdfb026d05ce52383c082db15942f240b585e60ad43c180b480df163c258806e82cb0594524405f94ca017a006c2bf0d5212c462f800c8287291453c88db0f72290475881430b0e17842c18d8708b6051c04a41438286293c4d18a4514f233c45208a4915120fdc3dc88db13da0d744898a4708b6081c10a8d13028e055c26b83e90bc6274c2cb414394f21ee446d853314822924523845b012608544d98d13028606c40618e1d07d905ae241849306e105a64738bd7011e034c58e4165977226d20b1cde70416354c52c416189060bf20afc50112be24a410e4159830e290a0a9c30501120ad20a6c0e91c5504f635083b0809f29245dc89b280330064027413986d21832082c16919622f5c662804309221fac082413586c6021a069cc711486317c2108b3f1576034a098c36f0309049e0128282824b239c280835d0bfa1f145684123949e04c409141219c620264084807f1b12098c03d411d911a0ce2088c78713220bc2069cbd701a62cfa07dcaf902d5034e502844b01f62002050ce330132034c097809b0141043e7198098821b060c00b842c821706d42dc40b7813602da069c0d3149d04260488893025e38fa052ca4f1c7e07dc05240d39c7e034a082c6b1089503a62bc84b681cf160c10140678796019a070cbc707f6026c2ec80a081bf213413b409f9c86)) (q (ReplayFast.packedGroup 6 0x17c6548e5d149617246e48db90796317c1e884bf005a0c0467989270b7e215c0028a4f048229045238093042a310c5dc84ab197a290c6198e3f0032317c5218005149630cc6f58d831b9204ec00e82eb17da01ac0828d79174e0bbc3ee80ce8033289414183cd00e201e455b8019053900761e88cb1198a00145258c331bd6360c6dc8dc9004a04ec2e28c71008610841c78101013e14bc5d3858f167e007c50280888033007452585c91b9236e45eb83cb07a211c41cb802d15ee33cc49385bf10ae32c46f58d83148238fc52788a50116051400c408b98e2108415f838f0202027c2978ba7023902265eb870b08962fb2037c4ad045e313a02fca411496293c0ac864100be018c36486cb0a620b8a02fc0050482291c049821518862ee42558c33156601440c786c90d96303c038853119860fac1f28aef07062e2c142805e80c7291c0498215188612ac309874313da001412080df046a05c41ac854305a22674294822f028e2adc0468727050600940ea405f879a313a028ca470126085462184ab0e8627b40028241046a05c41ac854302560b441178c4f011a049a016ca45149e001413c845718ea0562006c18f045900160028ab1001900165228159000a00b41ec4005801a291439a802d031e00142028a451b0e2914006800500a2104c0ab843d148e0b942c1802d031e161c0d181a511b6106452082c30fbe322c511812908a50146002800d148a1cd4016818f080a29146c38a4f000a0b94006802d06e900165228d87148a003439a8051005a063c0f581e303ce001402f8a470f72003446d858700c500163ab81cd0b12236c2c38a230f72039c5258a4106fa23c408b872b148e1d445b88c3b005e2684359815301120d942c388db14460b2c3dc8a4f095602dc3c1891d000a313c096809c80c729140068051134600b4176405f801a00b45228735031e293c52381a3034a1f7c568899313da161c0868098800b13c446d80fb0009015651180de801b00b4524827d016a00b45248a47034a068c0068055106629144f7818f00be018c524802d148e06940d1800d00aa20cc52288e7031e23dc03784c50fbe158c50e8a17019101be4f7854f0f0e049456882f5132610f41194063949e3194094806280bf153c47389930bfa10f42808787075208cc2754055816a014402a89a3005a292452381a3153e0034522818f1482024c489878713de153c47388390f7201041ce843f0a12144c50e8a17064612bc2878c7d187a1a4416183cd0a36030c4798bcd048e16ac62640559c7e293c028859f1b06339c6b783cb005a291c65481350746212c1b18e5d1b92291400689ef0a9e239c3c38111024a317c1e88af719e615cc2408a410126015441c813080ab37ac0208bed0b9232f404b88571aee10cc3ee8055178e0c941fd80a501ba0c9a02acbc707f60362006ca45005a063c03788db0f72003402a88f7141600dc2d580e080ab29140ac8e5d149617246e48db900a2167c6c18ce71ade0f2c5238ca9026a0e8c42585bf10ae0d8c006806f17da29043dc88db1bd62914097835d197a015462f809707a2050c2198af71c7a36f42978cf3014200b40068913148e29240378a4513da384c72e8a4b0b9237246dc80510b3e360c6738d6f079632a409a83a3109616fc42b836317da29046f589d5128638ac28e84b90c26317c04b83d108662bdc6de852f19e6373402f81db01161352050cdcd03b6037404584d5064e0fec05040bd94861d0c28287b911b627b44c8861302e202f407b400d80de236c522802d031e00342b18845143a285c3418a47019303243dc88db014627b468c85cf0c160fdc29686870b4219cc11040e193da0b44284400d949617246e48e3f00a201bc5f68deb1b72339c2cf8d83148a00b46b783cb148e32a41b181350746212c2df885700aa290c62f83d115ee32c467981db02022f1c1fd8e5d014a31c4210800d086614bc06cc121029a0382052ce5d1492068c54f8a4f1482275406d8df11c5628945dc874d03e208341b48201014901be03780b5948a0562037ca491482031c0378051005a291c54f88f7054e291c5248a41018e173c01681a3034a1f7c568843d13260fdc0378a45031e02d452289ed014600b40c78549021a091c68c40b593da236c3dc815f0132287450b83950c2208ac48e86870a8619cc09b83b681331ee4002406f9496292401682c300aa290c52080c706de1ee450a8a470346069404985cf0fbe26841fb82010462014452789a3148a00b40c789ed122614242578da90d22104440188b10b3501ae5f680d318e2317c5218bd701ba3544037405f9c620264084807f1b1201ec1548e551cae393c1dd8e4280ab2914016818f0a0a1d0c46d856513da264428288db0f7201ac547805e80a329140ac8e5b148a014402a8587005a063c4fd80d914460d8202aca4100a200b45248a47034e02d452289ef034a068c0c784cd00a902d65248a4714822914020802d034e02d206ecc5f17da2f5c63880d3023a176a028ce5b00a20366016827c80a30144522802d031e27b46c381591482036406e8a4703460694066805580aa293a06cca41148a361c52580b5148d033648984c280ab1d5422b8ad11cfe0d542708bb900aa173c0b38b8e816b0de452289ed005a063c54f81a305d2024c52789130a1212bc5598259144a) (ReplayFast.packedGroup 6 0x36522800d002d00560038a4b000a30cc520400d8b4e190407c849e800f0004002800714820de45238093148a27bc00b8913107231146c382d708ca0aac0068ab3095e0dfc7098c0907122a22006ca450081001e5238a41002a00b43ab8021001a005c46b89a31492285c50e8a4513de153c002891300d2005c16b8a49042a20e446b8a4513de153c0028393072232fc5dc818f144a3a64479851b048e3b341158d19125a0d2468785f5056a1e4c003818a80d3306c142827f144a14e45448cbf07ee1bac6878df7028e178c09189bf19a9008e52480050c65003600b82d7148a153c0348001005a1d5c5238a41149200340028553002e0b5c4898839148a27bc011827f0b662ee4512813f15c607a44ec83891811008e038802d000229043ab8017000a2924006855305ae244c46b8a4513de153c2228c75183605ec0bf80231a0a3024123816f1a3216da011ca471492085404983f70aaa2a24011850901fe068c51284af079a02c439381190ecd01c641c8296801b005c01682d7025e38ac0008a410eae008471e8ce7107237ac6c18cbd148a153c1e58ca906c63724638806715ee265c00c8cf3001a0bbc2d185c900fe12e444480511b1201ec02e8593178e26f40348d83079632a41b1806715ee33cc1778071197a291c522806a80d3190424f4021948e292410a8093000a0682006ca470a9e0f54021842119a2334c62f80210e860032016ca451b0e005c4d18a4106de00141408a470126000400a8a4513de153c222821519be30cc0638839005a052201ac5d9112601446c4807b00ba01a40a68a50802b29146c380171482291400089ef0546005c3a04001948a00540008a411492086c0d88035000a099c0ee4035948a00540008a4904fa29040398015148a0004524821b036226e406181b915120b1c0028a4704ce128c04980db02c203140e18487006a01e421a8139038101e61638015148a00045248005148e099c251809301b605840ad846f08a204e2039c073148a005c0424073948a0054000800500e609fc5208a49148e069c133816480e7290c52280150002292452381a700de0e941d38165148101be60d800480a71fac0414015802a00ce522864100a6150c0194053948a27b43098743004e14ea019c01705ce3852013c01705ce3022010c9fb0a9e235c3098743002e14e403e8d0f01c61e1460e4015804e01bc52582c7148e128c5218a4500422904029848b06360c7c6c3800504f200540d3835b02c50086002802704f201bc5258a4714861114524835b1482292401081a709460de403c805301260e9c4aa860c804f29146c3807300de292c1638a47034e290c0138b710b0e128c0028032807732f46548bed01a6019c4cb8c5f148631c45228439096200ea039ca47094601bc3904027948e009c1d283a7005f013c520402780de36e46e48a4b0b920f2c654836300ce2bdc67380191b1a291c52482071c5631c462f84211486291465e899707aa33cc1c7810107fe005c097800503be37ac5e38091148201ac4d9802f0c7a38f4013406f80de29142a7873511ae161c687875313de1b1466a8a4113de153c46b8005077d01be5238a49000a29044d980bf018606e441c838100e5017e0378478804f37342c984a714a20174728805f004e362203fcdc90b9201fa044c5870a86211c1e2408397ae019c65e8a47132e010c2488ca10e16023a001c003100a067c085407f8b3e17da038cd831a7601c203ec8d70a72198c4a840799b5a32fa00bc017148101c62cf8bba80df015c205828a80d3395c16d40639caa01f202fce550479017672a82da80b735e425a40519cba01fa016c141084d0096365805c803f054402d401d86da249a00cc397124d005e5228d87002e291c10a8019003e0014527802f0ac1005e5238019003e00145228d8713da3b142c38a230e6a1b140128a450d8a006400f80051446161c5238d87042a27b47628a4f0732128460d835b088a0a1c1c082c7012633dc017816b170a00741078369002d009652186130c7e1904486872f04e20b443ac8051108a23dc012802d1866040a028ca47003e006452785dd08b601440a3837d023e08ea016ca430c7e237c4688a5b0af62624185402593c6280c4f0401f800a006400f8a4714920854527809318860e640168a43148a0092016c1b1035900963a18a4b0049007e5228a4b080200140894019948a007c5118019000a161c14386c505f6306c1e986c51446290c02a8613005a26441eb401f948a007c0ac402f948e0854049824118862ee200fca4f000a162a004ca4717ae0f2c1808009111a007a016cc090059002665e8bd707960c0462a8da5001100b63a180830a8608d200fc0b900cd006672d8a4f1482291c04982151886006400f802f000a29143ab802d14862b4c0ce402f800a06f45218a45005b1d0c012c9ef0a9e184c3718a970c821dfc604401f9cb629140028a411866293c1208019148e024c10a8c430eae2ee40788a43003e131a00cca450032292c5208005144629245278241148e024c10a8c43177203c40ac401f97722f7200cca451b0e29045258a4f0032007c0028241148e161c3628055004a00141428ad2804b289405486490f8616ea00fca430c821b14031401d948e024c2558ab3005e311c12b806f053a0b240a0806909d20fac215401999ce))) (q (q (ReplayFast.packedGroup 6 0x2f7400d4007800e20e44f78a4f148e000c05d8be91486002c46987b9010229041ee80388017291c5208003017607b41408351000e27bc5278be914860f7444c82f9078e173c5ee8ad1056e0fdc21d82d10029001e0018a47149600161ee8a40800700143ab8a4b000e07fc0018047088a002c03b8a47000a1b1451184291482161c5238a23015a08540498be6801700143628a23000e161c4868a47148231bc399863f00aa184c32087b907923ac400e4009988a1ccc30982fe800f001452185050451001606a8158800701040028237001e001400b89130006041c07785830a61000e0078017122627b452380b3000a000c6388159148202b410a809301e6063c0d18429045e0084003842118be184c00c400799ce003c00b800318e22fb402f805715ee33cc489800502b229040568a47042a03cc0c785211b7202cc0d1842913da08bc01081db020217246e48d6f01da0e8c24e8d8d1bd62f1c1fd8d830ae6268c3dc859f1c2632a465e8997012604bc00383d51b9a2954253800d001238f40878ab7129e004c0058327032a2cfc2c78cd119a61fac2e286fb171623e2010cb4b04b202aa007ca471482024c0568215149e1ee4255800513da003c2c386c511b61cd42c18be718ce04ac3058686803b19d404a400f80062fb402b8a47148208540568159002e07241e58c71001e021c3dc859f1b0638fc2e48dc9000a35bc6f58ce701e60e8c654818f10962bdc06f8cf30ae617dc65e899700462fb402b8ca9197a265c2e48dc90b3e35bc1e58c71001e021c1d1884b15ee33cc2b985f70f7237ac3098991004229540068db911a60ca41a0801d0a41008e62f842107aa29540068db9158a148448e8d188043010c6688cd30fd61bec04c401d8cbe0bfa00bca4702b2364a007cbed00bd00165238a23148202b45f481588007000c52380c1001d000e0028003002e292c52382130f0e0b7c0608197141201b452140058006291c06080608007000c52780d11226005c5258839148e084c4f780c1150a063c709844f140e1ee416f8a1703e2282419780048007005c17c801d070e116400b8a4b148e084c4f780c1150a1ee402289d5031e290c16f80030a3207c450e8004803b00745218a470426030450482de8007005c52588d301a220e452382130f720b7c52084ab000617bc02c401d949620e407a85e50265005e52080c1002e2afc521401b93da033200bc0171b5e268c0688a47012627b448986130b4e02b428c89910f720b9c00d87b9002e268c0688a4713da244c0608b11143a15f41de89d906a612bc33986910d121a04102401b803a264436581a90036302200ec9c90a12269c00c85310a2e2e2434888a90fb20af449d401b933a032a00cc7b90a32268c2d389c90a2614244d38531140e145c5c484fd0d22226c2b488130ce603ac3434017815a03045238df1002e1ff42d9401781820ef452785ef03fe02f200ac613070a2644281826e800b0d4c33980d6800723241f9837d169d000600b8003148a27b40008037019a028c6044003816a291c0d38019074e0e940018017002a291400080051482013c1368031020e06e407282b908ea0d6446d8d05049100665228005000630440ac4003948e006400d8015000a000c52083a5074e013c274828501ca11d41ac853e8007000c05a401b802e0004002801b050200640d38539074e0e9452286b7148232fc083847a8037290c001c1a700320014222890b004200640008017000a111448586b7148a069c00d8539074e0e943ce84af003a000400b86b711ee1e740c080030f82150c14c8107005d00765208215197e041c421801d047100861cc80010282005c3ce8779028e116c520401d8002005c04481bf0aae01d200dc3f70e6a2a2452040198066290c00b8001000a11146cb806f106a09fc0d38539148a1adc5208215002e00043ce822312260b9c0138845009e024c15d82990a7a009400d8254802b29141218000801b17246e48bbb02022f1c1fd8d311b9a129c01a40098136017403180a68003000405a4007995232f44cb8d83148a0f540a54001948a361c0048a47000e292c00080490629000600b89a3148a361c0048a47000e292c0028a41012630cc10a8deb001a38f446d87b9002a000451181d70a1900065238ce70046000200ac7b9002e268c002824c801b291c10a8093000a111400b82c4800336e46e48a4b0b920f2c654836300ce2bdc00c8d8d19e632f45238a45000200ec035838f0c7a04046e683b5094e0fec01a4009948a00044f68017122604bc7158cbd148e001c52585c91b722f5c1e58ca906c63724002800904f211b42328de715a6019c15782ab0542117471e8af7132e29040498c33156637ac257849b1c26142429c86c519ce012c544839719e6080452c8333015e0d5c1488bed0236023c24884bd1b1a12e444480511b1201ec02e8593178e26f4634805b172201aa004c017148a00040048a230d8a0154083833b109e2b02004ca41002a37ac00b8001025e38ac0038a4b0b9236e41e58ca9026a0d8c5228dc919ce008471e8bed005a06440048cf3003a363425c888900a2362403d805d0b262f1c4de838f012e0b9c006402d802e04bc7158cbd149617246dc83cb06c600046e4806715ee265c00c8cf31b1a12e444480511b1201ec02e8593178e26f41c780530085) (ReplayFast.packedGroup 3 0x1562004c00300120a340058839000e27bc3628a230975002e00180090336292a004c0070d8a00145258485000a292c3c3800903fe293c00589ef148e000c05d8a4101261eb43ad81a50fbe20e456888d30bfa16b409840099486001c0028a4b003e0022005ca47000602040028a4b1066001c3628a47000602ec520836f0126234c4d0806510da21d44388c2b00161502006ca47000e292c41989ef09da16642788a43000600aa005c1410ae900160018a470009001e523800301762fa4521800700160204006819b14960bdc026400d800602ec2e7808117d2290c2d3803d00060012005c007148e000c05d8a411366)) (q (ReplayFast.packedGroup 2 0x291400180011b0d000e0018a490d8a00a4001c009148e364c0038a43000a0024523800300160a340068a4b00920bda006c003069e0844520400b800a290c2d38009000e161c3628a4700060b9c2cc8b89053200fc10386c514861ccc4f689130029001652380091b2600145238009149e128400182d9001a) (ReplayFast.packedGroup 0 0x3))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 8, ReplayFast.get4 done.1 0] = [0x804100800a000004080006000000004000800008000000010040000000000, 0x804200800a000004080006000000004000800008000000010040000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x804100800a000004080006000000004000800008000000010040000000000, 0x804200800a000004080006000000004000800008000000010040000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 8
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804100800a000004080006000000004000800008000000010040000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804100800a000004080006000000004000800008000000010040000000000 (by simp)
  refine peel_all [42, 52, 87, 107, 122, 157, 158, 175, 182, 205, 207, 219, 228, 234, 243] 0x804100800a000004080006000000004000800008000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804200800a000004080006000000004000800008000000010040000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x804200800a000004080006000000004000800008000000010040000000000 (by simp)
  refine peel_all [42, 52, 87, 107, 122, 157, 158, 175, 182, 205, 207, 219, 229, 234, 243] 0x804200800a000004080006000000004000800008000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
