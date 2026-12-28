import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xc214427849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a631461883)) (.fork (leaf 0xee1a433863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16224446889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc59833)) (.fork (leaf 0xb215422815) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23bc758af)) (.fork (leaf 0x15224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ec35863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f89d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21d42a835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb355f2bc)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e22c457831)) (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x15a29416825)) (.fork (leaf 0x1be2844f897) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8b9)) (.fork (leaf 0x117195) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe1642b817) (leaf 0x12581a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19a2744888d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x20238440861)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbc5712e0)) (leaf 0x17e2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc214426811) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1181c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45a839)) (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3945a8a5)) (leaf 0x15e2b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f821) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x72064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762d459893)) (.fork (leaf 0xe615c29813) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220430841) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xf61b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b452825) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc05792f0)) (leaf 0x1de2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xe214427811) (leaf 0x11f88e))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c31847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744a81d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21642b819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4c821) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb615c29843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f841) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21e434867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1be27c4781f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da3ac668cb)) (leaf 0x1d62bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2444788b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca29451825) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842c821) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11d80a)) (leaf 0x15e2ac5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c2a853) (leaf 0x120890))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec578ab)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1722dc598a7)) (.fork (leaf 0xb215c29847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19a2744688b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b42682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227448821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10f1bd)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x17627c4d88b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33857) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1de2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62d459893)) (.fork (leaf 0xea15429845) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb155b2b4)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x1c61cc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xda1341680d)) (.fork (leaf 0x1422744a81d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11e88c)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1a214427849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822e45b839)) (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e62dc59893)) (.fork (leaf 0xea1742a845) (leaf 0x123896))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15226444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xba15426845)) (.fork (leaf 0x1822844f899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x87)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb4561234)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1622b448831)) (.fork (leaf 0xe615429843) (leaf 0x121812))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde19c17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xee17c2b853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744680d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842f821) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1622bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822c4578a9)) (.fork (leaf 0xb615c2a853) (leaf 0xc8589310))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13a2644a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2ec568ab)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844e899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x79072)) (.fork (leaf 0x17627c4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8569236)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1762d459833)) (.fork (leaf 0xe616c29813) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14622c41803) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61b43584b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x720dc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728e3)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2844e895) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x1de2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822c4578ad)) (.fork (leaf 0xc214426849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xce18c23827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b819) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be36c4f89b)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778e9)) (.fork (leaf 0x19623c45883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742681d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x5d03a)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xb615c29813) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac678cb)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xee15c29817) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4681d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c457831)) (.fork (leaf 0x1a615c2a853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1722dc59837)) (.fork (leaf 0xb215c29817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19a2344580d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc2b853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba56d236)) (leaf 0x17e2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762dc59893)) (.fork (leaf 0xea1742c855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x18628c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e891) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb255d2b8)) (leaf 0x1da2f4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722a453889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc357f23c)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xe214427849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c31827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc5a839)) (.fork (leaf 0xf21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62dc598a3)) (.fork (leaf 0xea1642a815) (leaf 0x123816))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742a81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11a804)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b454831)) (.fork (leaf 0xb615429813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043f87d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f88f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x16e2cc53897)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x10aa13) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbcd722e2)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc56831)) (.fork (leaf 0xe214426811) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43a86d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622bc568ab)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16a2944a835)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844f821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x73066)) (.fork (leaf 0x1b62744d81b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xe616c29843) (leaf 0x122814))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61b435863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728e3)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc0d7a2f2)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc568a9)) (.fork (leaf 0x1a214427811) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13623445883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x5b036)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21dc33857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e2d459893)) (.fork (leaf 0xe616c2b853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043e841) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be36c678cb)) (leaf 0x1d62bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0xae14c23817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e434839) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d88a)) (leaf 0x1de2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822c457891)) (.fork (leaf 0xae15429813) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf61742d81b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39863) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac578ab)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1722dc59897)) (.fork (leaf 0xee1642b853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbe16c2b853)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb9d6c236)) (leaf 0x1622bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc598a3)) (.fork (leaf 0xaa14c22815) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e899) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c470881)) (.fork (leaf 0x1722844c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc53827) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2844e88d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc2d7e23c)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc214427811) (leaf 0x11f80e))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2f44e895) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc54839)) (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x12e25449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xea15422815) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x4e01c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xe615429813) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f861) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c668cb)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xbe15c29817) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e638c59873)) (.fork (leaf 0x13e2444788b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b839) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbdd742e6)) (leaf 0x1de2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c4578a9)) (.fork (leaf 0xae15429843) (leaf 0x120810))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642a819) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101f7)) (.fork (leaf 0x16a2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac568ab)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe1642b853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c66851)) (.fork (leaf 0x1da1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb215c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb8d6a236)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xea1742a853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x18622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x129822))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f470881)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb0d5a2b2)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11e80c)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56891)) (.fork (leaf 0xe214426849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x104a07) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1c5)) (.fork (leaf 0xee1bc33827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2744681d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21642b819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (leaf 0x1d62bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2e45a895)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19626c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c48821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x6a054)) (.fork (leaf 0x1b62744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1dc39867) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0xe615c29843) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x20220438841) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2581b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1181dd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1be36c6b8d3)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc48831)) (.fork (leaf 0xb615429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x115623444))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc53897)) (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d81b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbbd702de)) (leaf 0x1de2fc588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xea1642a845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3346584d)) (.fork (leaf 0xf61ac3184b) (leaf 0x105603262))) (.fork (.fork (leaf 0x10413f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d439835) (leaf 0x138840))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb2d5e2ba)) (leaf 0x17a2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21642b855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19631461883)) (.fork (leaf 0xde1a433863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1422744681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x239c41f88aa85e726fc17943019a563502156cd75055a35da116ca8904590bc61788acc85f315dc1f742f391ea2ad216fc95905bd046e799811b1e690aee4d282ba85df2cec17842e19d1a121c74742df8e82274216ec4190b550b4e7308e7485973b3408c8ece8593291c51142b19eaa0ac2163cb590b5d0b1643b8aca85772474112426d84da3d7a158c26d1eb90a4e2d88b390b4d0a36146873285232b341798b3704190a3e37586f705120a365bb873485171ba437a873285131bac37b8732850f1afc349427b8c1609aa13cc5bd048216b213bc5bd0b5909d6368899884df09042d9426d9eb204847ad426b934a1b144e0825a84d31f8c3ef825684cf269411242658cea08e2131c849108e042212dc927132d08a64b2822884b31bbc380873284af1cb45c2872e847323a4361872c82032b2c113886f020208b65478ae08457211442181088453258c0844227959621dc5d28870844b1b144de899684232a1c5468ae0841f0bcc566420d85de2b32103c969108a1b2c34941ff91d222a20fec967021107be1f88b4907d907b617c8acc83d716ac56a41e587320e4c08341e3831614420f0c23b05f1077e17c8b3d05e5077624284810215076e5388ad483b31c6456341d3936226e457041d18e3a2b1a0e6cacb0bae02ac14b41cb886210bc08341c58846107c08341c3884e109408341bd87ee0ff408541b79ef63e2a0aac1551bb106b60aa8dd6835305546ea41a382aa374a0d0c1551ba104960928cee833f0494676419d824a33aa0cdc12519d106660928ce6827f04fc6704197827e337a0cac13f19b9064e09f8cda832304fc66c41438286330a0c7c143198106360a18cbe830b050c65e4181828632ea0b5c15118b905a60a88c5a82cf054462c416582a2315a0b1c1411875051e0a38c2a82c3051c6144149829230720a9c149183504ee606815302762ffa0afc15317f502c656180b080b32b0c02c415d885a041a0adc56902b30de41f441578e961d3457041559b9a00046e7414b93be27840844145986630d404cc099159d02be35980af1595050e65b8113197104fe66a8cd702731dec565818d15a504a66788cf3036e2b22092cce3022e339208ec11d1919002e0058c9d191a049c005814f02a232740928c4d18ba31bc0058c9f190a31da093cc61162e318a092cc8d18862c2c622400b82aa04a40a88c5f029e31440a58c41028e30c40a28127027204fc0a1812500163e247c38bc08017002c5e74125824a2f720a1c14317cd04fe09f8bf4827304e46024127824e30520a2c145184504a60a8814f0282051c0a48c7318ea318c62e8c4d189e311461e8c2b183a055c09d812917fa2ffc5fc8bed01e62faa0abcc0d0e4a30220aacc8918ed054e0a98be9021e2faa0a9c12917d90546629811518a9053e0a0814b187d05060a78151028204ec0948c0f182230245fe8bff17f22fb40738bea82a3052460f414f828e30b20a5c14b02920514610414b828e30ba0a4cc17000630620a3cc250222309a0a2c1270282304a093c139024e300a09cc13f02722fca09fc143027e2f920a1c143028a3e1c7c28bbe828b002c5e64143824a2f6a0a0c12702763002093c139024e2fc209cc13f02722f8a09fc13f02823e147c18bbc8283002c5e5413f824a2f6209dc12702522fba093c139024e2f8209cc13902763e0c7c08bba8277002c5e44139824a2f5a094c12717be04a409c8f7f1efa2eda09cc00b178904a60928bd2824f049c0948f811efe2ee2094c00b178d049e5ea812595862f42005cabf178500260048b6f0015048e0048b6d001504860048b6b0015046e0048b69001504660048b610015001e0048b43001500160028af1000d045e0028aef000d04560028aed000d000e0028aeb000d00060008ae90005044e0008ae7000504460008ae50005043e0008ae3000504365628ac115b9042e5618abf15b504265608ac515b1041e55f8ac315ad0416557800a82072a840054101953a002a07fc903000503f63c2800681f71d6c00140f98d6e001a07bc68b000503d633d800681e7192c00140e78c92000a06fc0070c8e001206ec0070c8a001206dc0070c86001206cc0070c82001206bc0030c7a000206ac0030c760002069c0030c720002068c0030c6e0002067c0030c6a0002066c0030c660002064c0090c52002a063c0090c4e002a062c0090c4a002a061c0090c46002a060c5eb001102fe1c78004817b0e2c00240bb8712001205cc387000902de1c28004816b0e0c00240978702001204ac37d000902461ac8000811f0684002408b833e0012044c19d0009020e0cd800480ff0664002407d832e001203dc195000901e60c9800480ef06440024075831e0012038c16b000101be0b3800080db058c000406b81920012034c0c50009019e061800480cb03040024063817e0012030c0bd0009017e05d8004809302dc002404580fe0002021c07d000100fe03c8000807b01dc000403980e2001201bc06b000900c60348004805f0194002402d80c60012015c061000900a602f8004804f00bc000402580560002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xef4791439982363cda0d6c1ad07823b2a0d6c2cb1dad06a60d483c11d9106a61658ed48347068c1e08ec483470b2c768419d833a068c1d88df683470f14702419d8786384a0cdc19b033a0ec46fa419d878a380a0cdc3c31c2106560ca819b076237ca0cdc3c51c0106561e18e0e8327064c0ca83b11be106561e28dfe83270f0c706415582aa064c21e8dbc83270f1c6e54185835a061421e8dba830b0f1c6e441658352059421e8db882cb0f1c6e341618346058421e8db682c30f1c6e2415f82be06740938ccd0329057e0948cf882a7054c0cd8193030a332a0a9c12919ed05160b28399028a05840a9815f07ad150e4ee8767106e130a1a0cacf1d6a132475b4325864a2b2a053c111014e0d0229fcacd11d210ca217cad30ba610ba1a3c579143d0d161538177068e0d1228dcad314920de428d453d82220d02004c00915690bce00482f28a77044414342078222081a29bcad514fe276c5364535994632843a18ac68a6311dc5a58478871f038408880a90836091c1c7452580ce012423a452188f62c2423a41f5932a2e344cd41f3959207cc58f81f48a3f23d40048a4b13922ad228ecad50b5e2d7c2d5451995aa16c459e85aa8a2f22a456640cb822a032a28ac5af15a9144e2d38ad48a231444569450d90ea2b2a280c00711f9112e2258ace89fb000448244fb93e22b42090c1211545048e091861489e722ac56644eb914e2b32274c1150d7902c605780b086bb00041ae416d822605b2226c44d159d113e2278ace88a7114c56744e7823213aa228c451159d0206088808089cb043c0194391800a0e42271c51315a5135628d8ad2899b146456941f983f22b22265c1f3159101ce0018072898f07d456441f783ee2b22261c1130eb90a6e14d8aca853b0a74565429985322b2a1a6c00706990a7e14f8aca898327d456844bf82462ab225dca7115a912d60048ab4894729ac56a44a1915a2b3224cca7315a9125e5378ad4892b29b456a44938b522b5217ac2f515990bde17b8acc83bf077c566449182221a4a246c8af1599122e4548acc88c32294566418d801218820b3c51f0a4a2b7a093c18d158e049c6558ca10e86328a0a4cc610dc2318a093c46102ce323463b8c7d024e0522244c32d05f511b656688a7173222aa0f8c1f115910e9e1d383ad020d11ae56985df15a6062c0a7446993262e9c4cc44678012180c3104465943e2ea450b43d787ae302a0b3c16719290eee1dd8f4e88c70eec7a6446182ce325a0a2c145186d0e661cc8c4688bf010401c83cc88bb03ac123844888b72894514822c88b33ca4795857915a5115e2ba856315bd115671e83ff1c7d11260888423071d111e6ba88831aed02de1e580b70799111640f8237021a110e002810a887b36cc1988db08877360c6c28d751aee35a45a08d60887338f44ab8e3e886f21bc565443591d22292219c6dd114910be1bc851a885b2b2c2ef80a5052d107e56781dd08172b3c20a84b708a510260c488e51595101e53e8a7915c1100e1ca84db06b11006523833f142d0f9e56580ad07c7177c14b43e195960a9414f43db8ae606ac2a5433191da2b3419888f31595097612f825d020d0f66358872c85270a4c56a4179836a0bc20b4c6750cee0fba0b1c7ad0f5e04220a8c51515a5053e2bb83568287043c32841418f521e84084413f82f22b22092c48308fe2b7a08ece3d081638fa005c3d907b6049409f814719a6050c0b48163001605040a781511966328465a8c6118ee04746318ca3186a1b9c563411d9876313c08e8c6319461c7c622411d98ba312c62d8c71190a047464c416382c631ac63b8c8082d331dc0b48c851936002c65a43db825233f21eccd0f1a01063e0948cfa828f063c1ec81671936051c0b48c8687b332c40b38c95191a32bc6518b1d1941059e0a38c8118ed052609d8c66828f04ec0b18c6c8277059c1ec83db028e05241eb813a87b7051461c43d9873231221ebcc090cee301a1e3cdbf000e37021e2cdf9000a37ea1e1ce07127638221e0cec109c23b0a1decac91e3e157479043bb95a23d2c1a78f4887673dac0918f6c82d73dcc0048f7482d3058c638816b0732053c626416382d20ecc0a2816287670e64625412999e204a456687b119e50ec66f68ad306f637aa1d7c093159d0a5e14b8aca875307f4084892d13250e6662180af18890e3e0468080871b2b3c20b836308a50e2e56a8a7114e6259c115438995aa29fc4168a70870f287c5d68a18870b04e4057886b052d0e0e48f8a2b14390e0678185231e090dfe56585df064e0df6565832506d7029408543279596060c193415d88520572150c2a115950da6035806704fd0d8650c8b9b14410d7e1a78ad086b716b456a4359837a042c02681ee812f11c404b847686af0de42884355959206d42aa81f286a727544eb810886a3137c02983e8869f2a042df8ad481f31cc407c834b8e7a04321a4c31915910d1e5828282868b0a9c0bb82848687062414b4341847e020219fc92f126a042219ec4e107e503e639880f90e590ce60de83cc865327bc5684327854e0a7a192c297053a01e4191c2a902150c7e0de83f0863b285c4ec8ad0863728ac4928a1884df175c137431592d21b8c4c941fd92d207f2189c83d10760c464918108861f259c4918994861b1b144ce43098d9625a44ca4305959a)) (q (ReplayFast.packedGroup 6 0xde4238471d91d21e94458437b86f62b4a38dcd75058635da1a3c34715a51c661cd83a1020d1c5e56a883f1522128a38ac63b0bbe1c4e41f8aca8e23328c3a18ca08d0b2b3c73282e10d091c3e56681c106560bda385cf0d1dea3be2384cf030d763c12382c9d309311c0e1fc83fb15bd1bfe0de836f07e51be622a8e4a8deb09b42b982b10dd11bce30584608de3246c49081088a5b14b456946ef89a6105423846e789c226f41f44583945628820afc1730509002e0db858302be344c37686e70015057e0af800a8ddb19ec67f46eb9db213e476d41b7998a04fc6634145959206dc02381448dd33da40b546e7828e049a36cc6d70d56124236ac1b50d9315a42a546bf95a60de435ec5690a2100d6025803509c9053e0a78ad28d77280c500810c85f30de417c46b9815e1ac423a46b78212050435946b589c226ec23d46b38db619bc0a146a586e2120429046a386f2134c23d46a18dae1b6c084469f93a629d2079c0f301ce1cb207ac73301ea1cb234ec73f0e822b8234bc73b0d4e1cda336c10d0cda03e234ac73b0d4e1cca349c56b0a9514ee355853a8d230dd41ae44c989922b3a347c03b09c91a3635882568d171d1c3a28ae0880b10140854665951a1992344c3a107360942343cd75110e35da342ce6d0d073a0474b413b98ee04ea340ce470cff3874718467d9e06280c782467b9a4a088c693448f9d1a123c747415195a605445a484cc8cf33ba477c46719a4a207c69346699a96354a333cd75111235da332ca43001109461288253020d198e1228247020d197e43d865e8cc3130c084465f91022b8232ece851d35196e6ed83671bb9196677686579df63c2a32ac5e9078209b42b9818f0562067a329ca450969194643f810c89d321fc274464f9aa635a2106cacd041a2cac17a464d8e6e2e04398464b8e761aa4399464995aa0924323c5bd0925191635684908c8718b4238436786ce2b3a320ca3f144a288231fc29b16460a7231ec1090c62050a31dc5d30bc2128a113c51108e204e405782268c731e9c0da84608c6f2b542eb82788c6b19640a1463386920c0c279417f95960a9c0bf861a8c631e8c3cf81088c5f06c4083462d815e02b4396462b86560bea27cc9e315aa13e45694629866202bc396462782e6061c0b646258f4a291c50b46238bae1794251462194fe125230fcac9043e01040f9461d960a114230dcacb053e2c34150434f8b7a0d3c24a461986c60d7213cc27915a9185e198832b08c1086e10d821f03b9185627b84f5020d184e10d821f0215184607484d709650d3e1a78ad0860b0c6418183048c1f13c42b6460193b6277408445fb93b6245c27e45ef9272264a2f6c17304f917ae2648ace8aff3a6c74e82e11d02398c736456f959a1e8c37284608adb2b4c2ef81890a2115967738ef683473b7475c81a28ac73a4c75245619cd23a0a2afce691cf915467218e588a9f386471643c79c3238ca1e1c3c7078515366bd8d908a8f35ec6cb454583323592222cd4f1ac910f66a78d6a832306446a0410f821e34721e2cd051a390ef60878d168763341468b41a1834215bc75341a1832615b474a41938326159473f41938326158c73541938326158472d4193832610f4722419382c20f147174161876205840c981a11bc50ec61d88e1a82c30eec0b0855f1b510eee1d985511b250ece16f854f1af90b7e0cc854d1acd06660cc85471aa106660c885451a85064609481991a5904a608781911a31043e0c081291a0d00ce007800d021e014c0f28032823326a408c82de850f2064117844482a7259434c811110721ab4143405d8afe017202dc60f00b504ee09d8c9102a60ef46544181827606041d98c928237046c1dd45718ae20eea2bdc11b0af517a62b8857a8bcf3c0478845e39dfe3c422eecf011e1d173e77f8f0e8b9b3b8c77945c79dc63bc22e2ceb1035916fe7458ea08b6f3a2475045b19d163a7a2d7ce891d3d16b67308e768b5738e472745a99c76393a2d3ce3b1ca116960ce8e2482ab36740aa45a39b3e05522cacd731b0d16466b98d888b0f35246ad400b801634e22c1c00b1a6d04ee2c1813b18d1160e6328c7e82d73d8c0b5419f9ec205aa0cbcf631ecd063e7b08f66824f049c690415f824e347a005c1270016348a0a3c15f1a11049e2c1818f033e065c093814719a1160e0af8d0c8b03057c685416b9eca05aa136cf5704d90eee7a383ba8af73d141dd44639e86118a2b9cf4108c5046e78e811a8ae33c6c08d43d79e320f5a1e0cf1707ad0e6678a8398835b3afc0d641a99d7a06a2165cebb05960f0476342cb85963b4a2b7ce910adb39ec2b2ce670ac7395c2b0ce41087b38ac1e2c3b11c2d06766f4819c8337379c0cd41959bca06521e1cde103250ec60d083c3078a377c1d88dee878b0f146fe43c38786382a0aacdaf02a906166d6818482cb36ac0b243c79b4e05820d0c55f03420f1c6d2843d1b690f1e1e38dc28abf363c2a8cd790a9f358c2a6cd4d0a8f34fc2a2cd29033334540c8c1291a050606653815282530ef40948199032233246528180825304a467a43bd991e0ece6328c7a828b2fe40a241b797ee05120b5c1b702d60ecc7b8416b82d63de20dbc1b7077a0ecc7b743bd82d63dda08dc11b1e620ef4793411b82363cea1ebc3d71e5e0ef479243d782363ce21ccc3991e5a) (ReplayFast.packedGroup 6 0x14be2bc852f143d078e2bb81e290bf2044251485d8aba2b2242dc0ad09ae11c20dbcda306323682093c1b7024e216468d4127824e34ca42ccd251a4e2ccc68946cd9caa394c20e8ace8c6b1b3431a48578c02198205ec36d08f602f41f8458586be161425d4855847a13c43a34853959a21463d284a0909f00b401481f8909b0d3c425c9d315a120d656a822194ee1c120f1cad30baa078a10ec221043a2b7a415c10b0646024c03180690fa2032a177cd01078a2b246978d310cf6344c1d8420f959a0bbc107482588322b3a411cacd0606198c178422f959205dc11781f6904305043fe462b847618aa40dc8e70d861cca40cc0470285204e470873f0e6d204620e8ace901f29dc570480d89de13c43f4468d938a1a32142c283160a0a12405c95d1376264a3c5cd75057e35da3a4cacf08a22c14229465b8b86048a2e6c4e10f15171e27089bb03ba14c22cac937127208aa2c8cacd05e22c5417b42cb8b2a16446ba8d771ada35845a08d5e802b24e450c4011802200540ae837309a611c20d6cad5092a2e9424c41a3835a068a0cac1ad0b8d05960b28194836f049c69a41a38e9217320d0c7491ddd06761658e931d5505160d1865b028a06dc0d0419b8336196c0ce8e26900f066c711474b83363882165c2cb0e9506a675781a88fd303ac3f445798af22b4a18cc31915911fae1a987ea900b035c4ef833f06ce13f20dfc6c3037d00265228008891b2b34474848c8e0b1c1456a472381b21c8a401cad306f215e428846278d86237439f87308bf7258c2fd41a5834a189a395c92b0e55109627a8424873b0e74277870a8eaf257c3ab47899e063c141c087888ccb270c33243c58b020f123fdc41509a60de423c46af8d5e081a3fcc939126e04223fbca91092d1fd627784f1020d1fce41984948fdf3ab40d447ed8cea1ff2272c05509c90c1e2ad812285fb0c1c17e8ade8fd704240a0877910521f9a3f4c0ed020d1f9e3b384c28e5719bc39546c18cde1b023f2c60b0f291f8626d84b28fbf03ac04047dd81c2039408347db86a60d821a0c3410b8d1f6656688e512721e943e447d582520644180867b1a251f4e20c8e628fa3012402f82808f9f24b449987c08f9b3a5c3e5c74b1d520b2a3e4c7c108c11f1e4fd8f048c7f18fc565406980ce01ac140406380c601a414047c5803e005c565832d06491f0e47388b08f8320f441d81088f7f1c4456347bd926226f44c94349959a0d243ddc48b174613aa3dcc9310f291ede71e8b551c7d158e2b181a28f6b106456747b38eca0c46494831086d302f41b4810a8a2b2b542498b5d0a291ec64de872c8f4f2b240fc8af903ed12865668461170e12823cec791021224dc4c946d3958e1b4c631871118ee0602365c6cb0d3220ac3c7479b835e06cc08347998282285a3cbcacb1abe111c374cd691afd19662d28d990b560614169819b0b5e38841a08e350b8e392c2e78e5f0bd239c41368e850dd23a6c1588ead0ae606a41e087490cb11d7e369875e8f2b266c5c48992801323d40044323854e0c8a3c9c421099b16f42d940b58a2202d4266451d95aa1754120851c8f23256c4af81088f1f257c3578490884b10943c6c36307261a4221dcd850876357c6b4478b872e056a234c95d137611a21f6c3ef168e0fb2343c6870cce04323c4c52915bd0d0e56585df068507fe0ff8acc8e4335d43908d76846b0f3c5a283cc846308c411a8ade88bf02dc22f810a8f0f17ac4cc47858e923bb23c1c3790a411e061b2810a8eff2d14227477d8d762b4c0c481508dcb14ac56946e38dca1b8c084477b952229d227dc477168e11d20bac17509f51dce47384368ee305cc564476f8d76000c0854339872e0ce23b5c1870a211da6565829f160e0a6a3b2c6d10ebf26944ca45ef932617bc3af4125846208d4092476392721d7e49b82628eb70cc4472875b15951d760fe8a748eb702b414b475995920d240b980308eaf1b5c32242379a4a349c11782370215187626f80ad08e10e3620b83630c3a0e321a5c73b069501f60f8807d09951d564d289968ea709f403f82808ea30d941e9474f8cea1cc20b8c17102fa05b2385c41706ee186205fc0bf02151bae49889bd0dba264a0ffc6dd03fd195656686d108d9116622c8efd0bce1c2c32a448d8d8612322e2c4590ca915c622c857086830d042e241a38dd60d040d1439988b20e62165c341059516060db85808787196c1e14161836e196c0a281611c65065632d8194876706dc0a283b31b2d066e32d819a8b4b196c2d24147836e051a087c145036e043a093c1b7024d15160db81450a890b7e0db814505bd064e0a2865b036e064a1dec145036e0ef21ddc1b7028a0eea3a6c145036e0ecc6c84191836e05140c84129836e05140944181836e05140c0413b836e051409d4199836e05140cc8d6a8b0f002c2c345e988b217a208dc459023515ee22c857a87af11641eb43c188b20f022e6c6eb0b99171e37585c683530d040d441ad86823acc0d6474b8dd63b7a3a4c6eb1dc11d1e0c4816c8e8b041c0ae837708e106fe45d871c806307c401881f6837706ec0df8106886b10d4566472f959a0bdc58c81ec8d831b043d481428e571b043d48634838f071c0e481068e531eac2004727855a360a392ca2514522b82391c0db0cd603e2390c897112a043238fc4e11376))) (q (q (ReplayFast.packedGroup 6 0x28ac4e98a1890c7125c5da885e8e9f26f43a744dd89ba06320becacb0316186a0b7c17d02de05b2389c5d30bbe1c4c56a431f942e24c418f485b8f6e38a2420cad31ea217847a9443b9ade10ea0ecc63111d222c20e8c1d916e60742161c883056a2b2a15fc2c3057e042a393cd3b048634f2125cacb1ac235b4393424384962b344208243159520d639886fd02851ffe02083fd04690ce602083388f8b182c24c476b8f0a3bea37bc92d12660422317c1b90c5d1ba62a681548d43157c2b1447988f22c3423d46899a960ab46a986e88c4726fc32944fd82121e4427e461d82923234388812885430c8c15041818292060456345a39aaa35a42dd4525815a1f1226bc74b1c6912b6492892b021109e62eb84190b7a07ac5b3827888bb041c20fc0ab08e10ae60de82b90e0506063888180882f1fa4269888488172b4c30a83790ed50f2e3d684c2878704fc1944207815e02b41038aca86ef0de42ef861c869f1214051853082f72b34419846c824b02b41d0409782ca35fc6ca400180021e6436b8097158d03de20b8106812f26f45238a170f52000404b8acb04561e644b4899d0d5623bc36c86f70cea1ce204bc0010f3225a45238a170f562b24312889d07961a841e1817b0c4a2b3411d836100021e644b483cb137a22745238a170c4a2b345638acf0d4226741e180ed0956129c58c85eb0cea1eac564885d012e0c0c1a782f701ee04920bdc969137a19d4566830303c2083c19884a9094a1ec431680f70c4611c41bc8ad2824b0cc43d8409782222b24566830305ee0c1c198832f04ae18b407b86ab0c460e8423b809706ee12140928323020e042c0bd829a879700043cc89690c4a2b341e586e101d21ef21e5c625159a0cb45238a170f560784564406f80de0a5a1e4c23109950f0e35087bc874311c45ab847283c32b3418181e086f70f2c2514333959201f40b8803b020d04965648041024a07ca179c6850f95061611d872e82cb06dc0b24145836e05120aac1b70785045e0db8184816f06dc2d14047836e0552000c9df06c200045158ad0800326f44b380010bd622d2000c2f3022e277c564804706c219d44de80d501ae1ca43128967000222cc48b8ac70d8a267437e80b7015e1cd439c80ad066502de567837b10ba2b2456683a1079202dc1e688a5060601f2199c8ef15950bce4de89670f2a2b1a08bc0d713be18941b080d50e52045c56380af0cea26f45648acd12ce277c0008a470f2a1b144568acf133a17ac4d388b306f6245c56984150742107c01d84ad0bc2174c1798499090a0d7c049844e85e71b14057885d15922b342f0863b0ba6177c179824b15961a9c477886306062b4422e872f144a20d4083869d02e61cc40fb8333081512b63ca841508e2129c2528822883f21741e48ac9016e0f34452830300f9102e14387fe87430e8425684af10450f2e5d084988793105424284d308f1094653b869c822f26f44b381170bd622d208bc9bd13be18941b0896707920f2c08b8acf137a21744b389df002e007456386c5133a135c4d288a9122e105420f848506be11441bd8525114e2b4a08bc8b3122e19d44de8ac906f6244c569868912262b3c33a89bd1592035406b87290002026456386c500760104128834b022e042c0ee836508160d7c04c8acf159a010456386c5160a107c08b834b0e6a1ce40e880e906620c640ef88ab0e5d0946566873903a20cc4477831904a21cba344cac7159e10543628041115e045c1a587350e7223bc42d8aca879726f44b38795158d0f264de8967117219d44de89df06c2217406a80d70e52291c3128967158e1b144ce89a507922b3c26b839507950f261e489a50d8a19d44de800112261a2456483a1095a12bc4114689816e0f34452811706961ce419888ef15962b2456683030d110f264aa880507fe0f2245cc795158d22d64ce86c5158d22ce33a885d13be03545238955100a13f44a188a890b7177c42d48af959e042c0ee836508a109461288aca915b1b144d2899c9157092c24a48a98cea291c4aa839507fe0f4a453c5e10ba61262452c3fd0215135e33a896701aa20141bd891715a6121420a88a3159623bc3d884d7014611e2451c5df014a11d2344cac9159a132c03e872f0d12117a44ec0d313c21e6244dc7a511d2200244aca470282288a447c5eb12620894563442f95a60de4217807b0a211b3e4d283090d9e26522dcc5b902450dde1bb8ad28f33291c3cc441d883a2b3a189c929062519660db8d59059635b40aa86690cb11dee4ae877a808700fc0218296911300fc022847080c311ec0308470910f174c2f084ba910b12dc20a84b28c570c0c31548819c6e1be243fcad512ba128a43dc6c3117622c2410c0d701a619d441047e793ae1f9a334cd830876111c33446e586be29fc13e452d8dca14b4085487786b615040f5476f8cde18d22ddc2ad1afd10167728ee8853b14b414e411d8b76048a078ce3d1c7e0474202405b80b603c214ec6e50edd01e6565832d053a01e414b46bd95a61af42b4807b09a91f1619682968d7b1af456942ab81421f12152c2ab054a2b7a36dc9390db521d63d58acd0b220c0c564487395960a9c0c1876890e315a41a3486f87e62bec1f7486b944e21a65208a2290cf20dc41c810890c315dc02b83e88d9f1b3c0a541e383c62b4a36dc6db1015) (ReplayFast.packedGroup 6 0x12263ee848884ef106413b47978f2e236240ac815102e2b82323c64716ca2532249cb6509251f861ca87e084bb00cc212825c891b22ec246495382760ec24a8ce4b118125262158948929b108413b47759c3a101671a8e4b0b5a16bc20243cb93ae20ec3b087750795252e413887a9293174c289468d8cea23bc34644059c62230447c8e85080924f6772856491a7234446949199a96354c21e8918920b3a1c74d42339a4a08cc693451d9a960b7c37488b50e9910462de851c881b26ec36e899885730a94208840c856f0ae415b870291fb23f469248ff835e08f245ec79b03bd0a76781829d1e09102e548869e86fb004c007840a83370354066837c816f02dc0cd4047808e066a2d2c0b70b4909b602385a4832f09b40cb418f84da063a2d6c8bd0b59234645e8e72918322f47384127824e230208bcd9b022d22fe69888be8bc3178456944598016116220bc395082d22be4828acc8d6f1fe435b4863927a2b3211ec23d11fd10ce2198acc85bb0b7456a482991a22b32402c86315a909e613c8ad48edf1e8c3b745cd937a17323ecc9370fb11f9e24285df082a134c052837908f91dce06a8804871b0e3456744bd897a2b3208ec55b023919ae41487e68c4723d431141d183a22b1a297c85d0a5d168e33588ae8a9b168c4574033836600ca0aac54d02a9029e56586b10ee5026e04680a6810b026c042462b834e18aa3a6c74d02a9251e71a8e4a8deb0d0474d86f487ff0ffc1e843b9852e017c14f43b7876e0ee2410cd7f0a8d19ae41085a2881b103419143b3827e09f206dc0db0cd505961d98164928b26ec4cc4185959a0c0c0c24943868a16f441547b9936e1ee232bc5cf0cad179e180843c8aa3179c2a8454d8a8a0ab42a6430d924e26ec18649418d5a0a32341c683035124fe057873285df0bbc45f48c39c92230a25ec6c311ce12f249ec6c311a124ce3cd8488918f1e9446348218b7635fa38cc7190d1d1a061bc86808a4323bc41042578a4211ec35c84e104ad160e49389d30b0502a626f80a88e4324e449b87ea8067039401945bb888e3582178c79b05e1110e63b8ac71a022b24646871102910ad62dd8aca856735d46bb8721056a0acc22149239262212a219c8e7086524860d08efa8aa33c2c2a841b79c2a38a422a81b6923b38c447c4919915e0ab46bf49138b3e162413e49118af2274c3d28464921f24ac3e048218ef22082486c14108c9101674d8e6d0fde3a040d187cd0809242e6cc811689e73c0c2968f04897b209c45d84f2823b17c425e811c920b23943e084a0920724dc481462990e618a2481c9910fb1000649889d30001240669788be9097286c5d98a1686a70d4c0a08a1e88bb21744258a1e82bb057422e443187ee1d42054c431015123fe0b9874685bb16f416e48fd850e349a20fc431083d23ee05282a291f3391c461440d881a0a921c8c3f7072102a60548470850320fc250427f84fe2c7c14048f786023552479c30108890dae0ee836a88c70e64158c463056123b670f8e30915322a414d48e19c8e230c73648df95920c0c0d387a682f722ec0bd4005857e001434348af9aaa22ba46ec243048209245658851959a239442848af9abe1e5c6b488ae86d711ec23b836d06d523666ca816491af0c046aa8d68810b021404040bf88f6018405f43cf80820ff41e74079815a01e246acc77158e3234388854491a73a142df857f06821bd63f785cf0f0a3bec78583c10de91d6e498800080b319dc02c435d86e60d72340c0610379047618b811c87a71a0446143d187a62be41e843bb8776055232bc6570aa1045678181151e090a6619888e50eb62b2c59a80ad053123464748435173e122a0dbc54f036d14ee4938a22858735d41618d7686fb08ac29d417f82fe0df2050c0a1021514962928aca919f14141f348cd84c61c72261c7790985232e57088db1171231e47288b090ab090c41f82f106062b32340ce291c2a115434047e78f421de43f343b9877207ca0a1c673028521061eb86f48e1f2b3411d870e817b19dc05e424d849a19623eacd01029119b634a866c8bcb05cc42a44998bca175424c472786321aea15fcd75057e35da335c34b0e4619ac5c087368d9b041c32cc17302d9191e56a84210c8d171656682ff06420bda1a6c743069915ce2b982b089d70c6418184ea88b31b344208658880b21040d0840508b1052639381490fa9051636681490e4e05122a8c8410b8906de366855082c31c9c0a481b702c10ece0a48727076516b636685ac85a71b34169410f8292043a2a2c1490e4e151216fc1490e4e0b7a0c9c6cd0e4e05240db8192877b05241de43bb82921c9c1dd474d82921c9c3a6419182921c9c0c84129829204a209dc14902750c06393830083331c9c0a481988b0f1c9c2c3400b8e4e002c6a48d5c84db210413642b190820ac2461c6cd1cb923063938d46917f1c9c6a248bd8d9a397a43ec7a51456274c48f82c88ca321f43284033807600ca45cc6d111611bd6420857b0de922d61568d5e8d772b240bb87a701120a0a08ac52d022a1aea314cacb03062b2c15383270c520a6a459c4090eb5226e335881f113522be6c08d4b088922b60ee8ace915726f44988996900319d452388008a8f151c0b248a982721ff2453c85d14311fce56a8a7f0fe5229627089bb08e5227630a85b29107)) (q (ReplayFast.packedGroup 6 0x29fc286454b873e152a4e8c66f10690a7e19888ef053d0a6e05786b105351bfe37f810a859324c41644787896e1e1a4e6c7cb05c23a5a42bca7703b503ce35880f287132b544e9838889272b54249835a82bb177c0ae40d781ae034c09f885715a1270e565801f002e08ec1bf414982922b22456c01d002e204445684fa931f20fc4634979959200ec03e4769855a199c565463d8d8a26ec14645bb821219bc31e44418eca27420a3c127028e3402077cac70d8e03ba194c441065106662dd81648323033c4e6415183220662047cad31596060c3b4808f02a11c9e45d87268573064415c440b92ba102a4a6c833037d1e8e4e18ace849f093c4c740db8f46036a246c48d15990f6e1cb83da9293253456a46478c8e2b52244c48915a909de13b8ad4904f252456a4673904e19ca4a5c8e7129510462088ad488bb155422e42c795aa0b1c289450d95aa12ec5d88494880f25a420342c595960b1428647bb8f762b323a4cacd04aa1712370c0690bdb024c226449f8036005c11b443f8042007411b43b3959e0d94240874886bb077423c429393a6104a017c3f3005e0fa2038c071159e2b1c1ae8ad105262b4a1aec07115aa24dc49c89d9158d0a4e564830301da2b544e984ab131a24ec1d9843f0fd2198c47f81731596066c0d680990dc901c65698ac700e20d7456585d5095612c449c893713b20a4a248c025020d0d7637087d880e32b1c564849f00e20d7404c869912f22b3c12485ec86bb2b4c255843f12761a441b18ace80e312443fc81130fd201c41ae49cd8456130a2f6c30306c616f42f687e892f302644e644918956129c24880af0d561ab456585d708e20de456944918962263437080eb158e2b244bc87e90f362b4c4ed84910486066c4a449db847a2b2a4bcc35d00e30d8c567406f80e201ba128ca7b04a11f56340837907e51d9e3ea8ac8885310a456a443f8fd2044c3fc43b386c61a42194c367087e0ecc194411992f226d408c41f9827e1d9c1414037806e07e24eccacd11d2098c42949d79e0e3cf4420466591d6199239ac34b021a1aa439a49d186061ffc4154693906629fc25d45f583821834406869285030a0456641238bea048a4e7c5550469273656785bd0842112a4e5c241054a0a0a4e4c48b173e11824e1c093090a113a05dc0bb15a921862bb805708ee2182150c2a11595270656a871792ba02ee05d8bb50e2d06ee08381bb00aa08624dcc1bd056e26be049827e935b257c3dc49ab9d0e16fc1a085cf0bd205ac2b983c11e163bec3c287ef05c23a6a3c0c35f0b7a12ea3b2c23b06060d1236cc4e1067a2bf41f8441394560d82207c3771595101e42286d886470c8c56442b983322362153c2a705520ae4207841302150c8e191856915a50ebe083808d089901ae049806b04fd0c8e3048acd0c0e1b743b285550b122d9c191860911022b3442488470ff10c8e4408a69107e07d456585eb072e1d4419c8323080e0ebc217810a8673155400b80190671114e2f58acf03ba113422983af0f011d461fb836d0ea226f419e4751932e2b3c2f5875091032b343d2853e8ecb249c3038609159a22043b28ac6910318244b3896914d222024d4c48106da1ad2032c06500d5268e53f860114e9220656686310a7d1dfe4408ad4840b081410183e888ef2d341f5406795aa174c30a85188093019c024847689cb041c0f281bb09c91136567877f089901ae567806b0efe268a334cd53049635bc3344755924e1d524d1c06b00ca11324a2c6c512891ec647786c50cea1ec24cdc4d30b470de403041998302160468d89011aaa06642d1816490371a7440d45bb85be16ea3a6cd610e99264656a81fd0929263e00681c3131702340404237846e2b2245ac1bd0469101e121883304fd0c3620e841503e90c064d2895d06190b0620382c082cb06042c08d1b12020ec418089191a960b7c0b288b50a8d24f62aa86d48c5f005c00c801b08050f5e1eb893d1e11152e31785550a9522062ea81ea8fef137c0ad43e39596062c1f1442984c612521aec42906b90af616985ae856f0fdc1fe82bd056d154677d87090aa102ee56a883f0fed025605d80948a4714a42918ade812b02542714449815e112408346f59c3a220471b88c10b4e3a142d685bf0de90abe15787029307042c0de804f07e90b060908ae0857b0b0415e810a885f2b4c2e9842e8f8f1f1c78149818ff2267205cc0b9064517462e884dc92fb19dc02b872c92f72b2c2ea818b052d0f6e2aa83da86fb2b4c2e9837c92e7013c1fe83ec92df134c259496d8dba22aa139cd7f022d0986130827303d525ae72585ac91ab31dc5638c8d11aa1c4421cc6e9088e14721d2c4391c290d761d2835c84bf2b3412f80e10419258e333891d8e3623f2478c67703dd0f761ee86808d0f38a422a891c8ce723943d28672896b26e454988f10969164656683030cc6164215fc6750f61065e3438003057d05ae0cb816a8ce722ec45c463584821e4a2ddc5470b76059206dc6730c69036606c80da92c3106432441a98d0a06a24acc8071c69255e74c81a88cc318c433042c597060b120d8c1b10cb1067e1568ac911b2151c6c58445033e110a2f2c1b10bc909be2de841904dd205e2de84190b65122612482768107020c263419f860612220c7c18f033d195656688331176195220fc5d7083d) (q (ReplayFast.packedGroup 6 0x41407f8071159d01ee28d88030af2291c03d802f056202fa134c4d311d22b2c4e1832704d202bc31682650cee06f40f7426986861d12038c7a515a20b8c17680a7104e0e544e984d3020a0de456386df00e2274c4748579148e291452083e90cee1cb439880af04a20e840b6c713110d03fe689814703020bbc6ac8711191a1d9c6aa843b11d22b4c1bc800b05961e9473c8ea30eaa251470a811708aa16943a585a9159e399417080ff13a612fc4a6826915a603fc4a68d4b05c2115447487230e22323477a89311c5238d472585ad118216bc74283411d361fbc3c28ac91a022774789816d02fe205c79e42699326265c20e89670bd626841d982071e7a2b244ee884b13f20aac6928d27093e10fc40e87e304d20dfc0ee8453106a1f0411685850d710aae689814703020bbc6ac87671aaa10ec00582cb0b4a16a473c8f130eb6340471481650ee9081e2e984cc82ff3bd420286571c3a045424f819882db177c2e98acb1e7a1a542a84105814e0de45638ad105da0ba417186df01d2039407084df020a2b3c49c893712761c2c08381130ff203fc3d289d312d2098c4cc871511660e8445c8707040d041626f87a51326265c567841d0bd60d3c3c68377020e2b2c1b983b302e2274c4c7810b15921d644ee88a681ff2b542e982c6808b0b1470a816d0da61604093800b1d46029c73c8ee515a20bb436f8399159e399417080ff159217ac0538399159e2b4417682e905c60b641ed89d3008a10744bf896912ce0ecc0b186131432285c5148a25081a114c0ee810b05561784082817f09f62a2405780a310362b1a155c781107e11ac5654045873205b436f85ef132624ec49885eb059e0bb4567884d060e2b444e982e305b2184c5698577008a25cc24887f281ff26644cb841d01fe25a449d82ab02c624c43fc81130fba2b1c22182ef1ab235544a282cb0876045c2d28ac907b63c4c5698ef508d625342bb8acb1abe352c4b988e7088a1c8c08a80050a8e046a248c41908a5011656785770e2a1c2c0d2897309ba114c4dc804509220be21ccc2ed159e0dce4b08ad4858b05b436f8755158d0ac620a8ace82db0e5417482e3159e105415587e915922b4c0c3817302d90aae1b98618843f186c1548aca8433098c25140a7814e2b1a0fbc04f043e086203fc07f011207da08dce29100e38d42d386f905a6230474285bf0682173c74d87ef0f0a3bec78583c10236063c15883991e0e3be477487cb1d2e278474041d191760742053c0a715a509be1a28555067210c408540a784de029c56584a705da0b8c36f82ab09562b3c3c687e911fe2b22155c9bb159e22644ae85ee80e30bb41748071095e285c511828990ba1b22137c2e9094e2b240538acb047a1b7c38e88c5116e2b4417682e304de12ac25787e90d220d8c567426f8f4a2b3c4ee8622849b084453b869e83a70aac56540a7959e228428a82e305da129c4ef80a701d221fc56380e101ca2b4c1378ad105d21b7c1678425020e239408989df10fe19cc46387a5116e23143b88ac90f02093413e89dd050604e404c89f9058a1e3c44587f903a61ed43ca895d0c91029e563851504de0b8c17684a713be029c09c86b111ce0ba436f8ac9137619641448ad3094e03b440787e885130a2445882590072227a450c2e305da129c5698ad113a62b542e982c6913f2b4c56a82ed05c6129c2e982c68e2f29dc4d08ae084df0bb42538ad1113e09bc38b489f85c60bb42538ad50bae0b1a28acacf094e0bb4171883f15aa16f428a4623913226ec4e9895d04ea27e44d0862291332b542ea82c6901f07143c6475786c60f42144c7af051114ce27c8533114d0fbe0de836f07dd184e010801d159205dc30988de8197237c10f8ac880cb2b3c034809300ca032a206c85d0c3d0a264dd889f11421eb43ce87910d5a1d5c144840c894f129c56344ad895a0a4a253c9f112ba13e4569871513ee0de44dd88e905c60b6436f87a5094e2b444f884bf0f4a26ec4ae8ad309f21b7c44c88b7101e257427c8741134200e407680eb01d2185431e89770945203e31189f909da203427884ef094626643ee89770e0218f2253c8b10f86211c42485ef064e270c3fc880d072a129c0de8a170af20fca311c95d0422188c407869e897f28a446289a714f612fa4fcca41144a287a4fbc9f115a613e436f89f3101a24c440549f59c5203c42d549479c5203c44a349f3926218924f8cad305da2b545b28489159d27be3a089b50e65278670e89e093db265c5d789948a8b1514156854693cf0d941e849d993b22b524f0c6871cd9252e1fb83fd1055251648c854d12963582037c06f0fd1225e2f0858487db00941f640918122009c083475f959e077422641d18d360742378c9270ebd19164f0814b0452191201cc95d128900de42781ef007200da161c0af015a23a436e82be81b7042437880da850f349c6928d751aee0b0c44b828692f315541cb87fe9107249c441445f959200ec4bc845f0995279602181ec8deb2b3c73282e10de9278e20c81dd08f91f2647287c88747007c0108397037a0dbc2b4886e837306e41d1868e8f8720fc3e140c98bfe1742063c0c9018e115c2e849d993a62762240c371090211d2300c60115a927762aa89dc93bf178454882c693bb0e5c36446a58ba6106435249db88321252300c60113b3) (ReplayFast.packedGroup 6 0x285a011cea3137a38a42bb8ac90f4a0d1c2978a1713f2119449b8939130a385422a8023000a26cc4df84f9158e2b4417182d90dbe09a4466821f116e01f43928a770851008e56a8f3f00fa1854247842d00c2008c33987d30996352c44d8168807b2b5427c84e10dbe0de401e881106ee2b3c565834f107e19cc10c804d025604bc298889704b100f656a837909f2138436f8715159e04bc1d080a30431004600289bd014e2b4c77a800509c239e47728ad105d20b8c16c82cf06f20044751806d000a26cc4df8ad3014e0de427c8ac709c22b4417182cf016626cc4df84f909c21b7c2f087130ba6076c56a835f14fe29dc53d8715159e217c4c2896712d22b2431881d9116e2b844fc805d007e00f43728753027e171c0c8815b12f102ce444805d0f4a27e413480b280db2b2c2ef888900ba02c456a8f3d1e262b2c2ef8c770302160456382ef024e35641258d6106f2002c16587a5129a220c2218d4b0d12385419389c3055a111408b85a513ea06f42a3874b07e60f4c4a3893b03ca16b4469853300da00c4279426989f2029c563800509c22b4436f883f097e263c45b822d15c229dc0ed807d0b4201820adc76f03f902ce56a80b189ee1854048802507d1017627887f5074e00940ad4011814e2b4c00882b101da03ac30a8ad5107e0de427c8ac7000a138417182cf129a0e541f4802f00ba266c44b80690fa21fec567405d95a603b4075861515aa029c158837909f20014270826915a603b4075861515aa029c563894d15920ac41bc84f9000a138402e8ad30bbe0a5427180bf0eca2b3a02ec0b10166017402c82130516261c38a428b89c6184c05f426988e2261c38a401195a60de400284e105c60b6456585df002202941ca83f3064e06f212cc6bb03b9086656a87a509f227cc1bc84e100e22d340de83e90af2142c42583e7130a263c0d6835f0e4d01c61f883eb0af201c203ec4f9000a138405382e9059e174c27684f713e61e941bc88890c2a024401280230dce0fc4297807d037907e64f584c2833f291c3f6417f89a211fc23c412d882a0d72090c9391321046e6a582ad0775041670a87cb1c3a1a1c34240cb8b7a184c2068452808b1a64203400595a60bb41718121014e2b4c63b81810b02049c0058ac71dea011427c8e791dca2b4417682e905c60b6436f82cf000a13b427b84f50b16168478987dd0fd21e94751875511d225343ad84bf13f22b3c7328e150e46352c17082ef1aae19a416585a508861aec4a28117033e263c34a88b70e12046c065822d13420f6a065c98f116e2b3c25f80090196041438b8998800b029c5698ac7008a13e456882e905c61b7c00287a502fe03a43ad89f909be0de409682c5094e107441f840e82ff00143d28ad3158e011427c8ad105c60b6436f88e902fe291c312867504ca0e1c49789350c4e1cc40578a29144a098c3a081f90bc2221c28f825083f312441168acb07c60e143f6417f8dbe0b6417182e905da2b4477280a7008a2b4c79e800502fe03ac0768ac709f20b3c12c8315014e2b4c56380050dbe0b641718ad1008a13e417482ed1dca3cf40bf80ed01d6096438e88c50f4a0e5426983790af221c4283884b144a09a4255821908e22a3c544840482432b542e98277159d032e00488e9131e0a2c34a883f06f21c8c25f894d0e221e942e98a5912ce032c37d869d0d6e130c3bc83cb03f2043444589fd10f2048424386b8819734041bc8c8d051a1cc405786b90cde120445681dd03fa08dc2618165027e032c689419f89da3c4c27a84f7158e0dcc0cf811a86e73c0c38485030e760dca253c37909be1b7c56784bf09f2217c25d834f06ee0d7c53b8acb131e239445b87270ca606f457089a1132e24ec0f783f30a0e04ba096cacf0bc204b41d044918a3e094425d4405815e206a145c4070d560a2a18ac71d072a134c1bc894d11d20fcc1f4867704721cc415880af0e8611c42f0858500ca1c9c0de4259872a20fc389826882ff2b1c4a68d4b11d21c8c3d28f1309f239e4751875515921d6c5678e651c2a38a4170845502d331dc0c08581191a2b1c38882ef024e355c334800b059616942d582d30b5e0d0477a8ad3088634044a281170e9638d472588c11d0a3a6c3f787850cae05fc78181151a2613fc28181f6800b029c5698ac7008a13e47728ad105da0ba417186df059e20345b184f109de1f7447480050e9e24c418a899713261c0437e8967080a0762002cac9158e3bd4569875518ee06042c08127158e0bbc6ac84431aaa10ec714837900160b2c56782e111d21c8c7328ea31e7a39e470a897908aa0e5c2d281150b561e944a682d3128a352c2d7811706821d2c2e78e351c9623047428e9b0fde1e1477d8f0b10823c1c77c8ee90f961a143438e1d033e20fc4c780050a8e11146af83450bbe07740b4881110be2664436825882d3228c0b48256880b211c2dd4169837a05a20cfcacb1ac2067a1edca6104e9004605382d9002107461a581d0873302944564391898a196a097c12b025e0e821b9cacb0bae0a5c292893e8687106456743078ffe0daa10cc98d126e24e410c42c58bde128a024cacf03ba042c024844c855707741b28390820b17bc34f406f945614ea008c01100dd03fe4d0899880e324ec1cb884a808b01140538ee515a20bb417482e305b21b7c5698ac718ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee303899880d30d6c5b381ea80b726941844059959205dc03f8282800b0014569402d802e007c4154029805200b4265403183ba17b408540278ece1112012c57d0ba1004645b88c515c10016002839300221c2c567400585c60bb4008800515aa174c4128512800b0bb41748ad100220094013893b014e2b1c1bc800509c20b8c16782d90dbe274c3d284bf00b2274c01b8395097e1e9449d86df159e0de40898171047a2b2c472813f118e2b2445b87710cb204e402d89d30bc21c540ec843703fa02bc29881dd0062217429c801480b70e84057875903ba11ec408899513420e5c4fc810080b3041c44489b3137e05b43898a770e3a22dc392886915c100de49d885d0a720d82012c011014e2b1c1bc8ad1000a138417482e3059e0b6417680250fd2274c3d288e9129a05c411e8acb027e0ac45648771034a196409c819f006e01642f088970a1e10dc1f980af06d214c202cc7a506f201ec4cd8269017a042a012c011014e0de4568800509c20ba417182cf00b215e42bb85690002274c3d2852f142e24dc49c89851592098c31d888901de125402d8677004a041c134865880b70fc402d894d158d016e199831f07ba16343e8806908e501660088ac706f22b4400284e105d20b8c16782ed0dbe1e944e984bf00b60fcc02c85e102da174c2ef87130e2a225c2ec869314ee2b2c4c28acf118e2b2445b8289130a1b242ab8a23148a29044d98ae08513286442e83910d7626e202cc379000a138417682e900222b444e9805b005e004405383790a220014270888900b108f611e8ac884d304e420487fc81df0de44448ac90af215a42c189d306be29fc35d8acf07421ffc3e8810b063e064401285050d99016e3d289f305120b2202cc6e7004a04c4109805900b603ba05fc0bf09a909664ae881106ed095e18585f30ab616e2112c5a70b52216c71a421f83020ec210cc7a50a7d076e15a88d880f301e45654049883201220ecc5e11022164c40241918042006c15541698c7e22a20adc47b08ea095c270862d1595051e190832f15bd04fe121883f05ed04be306846082572b4c2bb837c81fb1fe40898425020d03ce568876d01fa224c44687250981034606888ef0d6e26ec07940f9922a241c27e40f5934e27b2072c6a901b21c22059ca47124502c67818f050cfa1f1c059403f9ada360a007cad315aa2b342de803f0026003c01e40a38dfa1ce2048c9ed1332257c3fc406d8d8e1bc45d787548087249c4f6403f959a2b4c0518ea318ee060456a85bd04922b1c3638ef5028e002c79f8d8d00da39e42e9841905ba122443b8ad11dca13e427a82e71e261f74646871105de3564165807d1c2a09b401f8931137a190433a822506c217ac4d089a70196340422187a30766344c6aa823708760ae448588070dea3c0c782867d016500fe56a8acd15a601b412485d305ba13d43ee8ac7014616f420c887715a213e403e8f131dca0b840728d8d15aa3cfc0a38ac7159a092463b8ad3014601b420c85bd0ba60b7424482cd05ae17cc2ff88771e2613d43ee8ad109f201f401f800b03020bbc6ac82cb1c2a09b471484550b563bd428184ff0162010c2708ad50b7a106443b8ad105ba13e403e84551c2a31dc0c082ef1e263b941708e791d461b1c79f88ef0d2a1c8c3848e6505a616bc1a085cf0bd205ac2b983c11e163bec3c287ef1d363a144608e4b1c6a1d2c485843b1aaa110a021c043007a02441f640e59e06051c0058c770302323438882ef1ab20b2c6c68e1504da38a422a85ab1cf23bd479f80e51c9638d43a5890b087635543b340e59d4616b42d783410b9e17a40b5857307823c2c77d87850fde3a6c7428e65118102ce50089ff01f2238c47a8ae081630de42e98889016100fe569800b030232341778d59059638541368ee508320b8473c8ea30b7a3bd41fb83fd056e0dfc47780b301ca13fc28183790ba61b1c15180af007e029405881bd09c2149c0458733069a1c0a072cd5f01ca1214049844c81cb0ff422a8e291dca13cc73284588167060438882ef0166242c21d8d550ecd02ce7818e2908aa16ac70a82e11cf23a8c77a874b1c6a392c2d685af0682173c2f4816b0ae60f047858efb0f0a1fbc74d8e851cca230203ec927082501b65668ad301462b542de806d01ca038401e406d958e399475189bb15aa051c0058c7703020bbc6ac82cb0d8e3bd45698f3f1b1a1d5470a826d016613b47898ad11dca01b471484550b560b4c09588ef0d62008c07a86950cde1c2403e8d4b0cd2242c3a58e351c9623044d58e6d07a6236448c844282572b1c3638ad515a613b403689bb0eaa39947518c7703020bbc2218d8d1ac2153446c8e1515aa051c6ac824b12161d2c5698ee509da3c4c00582cb04da3bd479f8e2908aa38d42d58e4b05a623041e98e6d13563c0c28184ff15962b545b28acd0492106431b837905ce0b3416b89e5052e11bc05840b395aa106456a85bd159a2b4c2e9851881472b541248b190c8d01f6365866b0f3901b652389310f7a26b418e806192b6050201ecad50832019a011c8ef07b100460538ad3158e001456882e905c60b64167801101ca038430a87f50079004627c80a715a62b1c00284e11cf23b9456882ed05d20b8c16c82cf002215e42848b630a16141c789888900462b4c008800516c615e427c87a51312) (ReplayFast.packedGroup 6 0x177225cce850b6d0b2e7428e9c8017002c16544ab9e7a17a223bcf3d0af5119e79e857288873cfc2f443719e7e15ea1a6cf3f0ae502fe05f8ad280cb0d34566400d801a1c62031c7d100c601920f5c56706e103464968466819f26f423b4021905a110a00dc0210035033647481ea818b033406780d08187031406140df81be2b320e4c3ad03910e4e11f8392859b0b34566414985460522091c55302450a8e0c082a2821f043c480448f85a616c20f1cad309ea078a23dc8910a01119e4db891712a90f6625b89e680a301440dc43718bb2119a0abc7c707b2055c23d40bf82160dc405f42af855e06f2204c48f15aa2b2425580df000a0cac12a8ad308d604ac0c584f5051207343398ac681bf1e9420440dd958e1b0c06e80de866739e419944af93aa0c6a255cacb0ce62b1a1ccc4d3072a2212199c57f06663a121a1ce790b6e16bc74282e11cc60d1a199c33307320d0a253c7c707b22b8224ec4f702dd12563d28a4710951246052848509f5123e4a68ac6891b20444ed42f18aee0bc212dc9b304b5006608887f8802f005c00c80f0874b25441d2834689032b5441989d888fb2b3c73282e10d4111ee7818f050f8e1c244ff868a88ef138423b86e688f317242d942c789f2274c163447583fa2652155c425051107461558e6c81bf037c0e8441d9ac2107456544738c16122a22cc8f706b5113647c8342888b249c167444394fe102a211c95908450d1e70e8346883b23dc20e4347864e0d1a21ec60d04d110e61cf84b70c2110de1bc84df10c110166c680051b150a8648d82a0870715e42b4840485d30ba41c1442d85d231dc1ed4429884212dc3f0442388aa254220ecd69081f0ab404b440d9a960c5a204cacd0dba20a2203c1dd082a11f2202c7a5142d0b8e1718d4b0cd10c7670e831c80af19dc02b43f98d8a11a21f6cacd106612320e8c1d1158d0f9e70f83c681ef02740854077883603da03ac07700ea131a1f1c60713250f7618587be81c3188456a408581c2091c04242f5959a07b459782f4854324242fd40a19596028415043db991a14d41c141ab959206ac2aa861e87b33c0c4ff8f048797174c2d143c58d8623a431c8ac8877b0604680412586f2177c26f812487630aa44d742e99a260ba21a3c951068e0e6642d8e3085f706d418182fa872702ac20d898a8723068c2e741c9839200d21c2c6c5134a265a1c1cd0105450df61fc84d107e50dee22e82348303060448088bf10b2087a18bc5e7012e0c5c1aec2ad06b90db664687110779006e269801b06da04b202bc0570ff90c4618882ce8153174c1bc80a886ef10641b4437595aa174c16e4373862a092a1b4c5d5048201a21aecd5f11e50d6e5658d61055a35a413941098212240445f885912a50ba61748d1b117e34044a943578546340205ec5870179011e00583150596092c02340cb8832032a1a6cacf08c2122c4e4824306321b82024c049159d043e174810e868f393446043439c9a234219dce4d0b590cce72588d0844b201c1124327900e38da18fc74b04490c763a58e36822f360408b43179b022362093c1271aad0c560938d588017049c0054149829210f2185c14908890a8e0a48d54830306041e2413b83021602084c13b078903e607c8108806300c4567415182a215120f5c82f0545031e0f58ad480ff01fc56640c38186031a06bc0cf01ad06660a88198859b1e9416642bf857e2b4a071c95d0731026e071809a86130dec56a4257898a095a0c8c36d0321096e4cf825a85ef249c4d281fd03e90bc61ca8158817b0b2c05e40479216011a05ec0bd008d0bbe523838285db1e9405942e982761602173cacb1ac20ab401f42e39596357c223803e85b3044c0f2405d9112017216bc155036d0b1616f82c4859f269436889ec8137108c04d424f8026093a166c8e505010b2652d84a0858b10e43a6425380e6042a04ecacf082a0eca043c087013a108c12987de831b176c0c642bf8ba60d5a15acd251a4e127c40f811485631a1c3db88f880d316f4034832309da16ca155c8f91186216c2a7402586760092151c79f10f5078e569837503c5035636b86ab057d034e06a80cd01a62b343d286e30f910a5e564830306a90a365648303035e05cc42740239376008a145cad50b7a00f2144c1070076139207fc9b101fd09e62118ace8247170c18b84b9024509a6002896e847b13b4304821984920692103cad30fea1afa0f5ca910456128a0efcacd0f42211c21a41d981c2026a0e5c52f0ffd022604487a683671b7c0028460834b10641034163899212dc455402d805a058c567419f9c5211542d5416395962b5420c837715a500b60d284df15aa2b2c2eb80ad033e22ec120831902c6067c0d28ad51596175c45d8241063210ac1ca8acf0b7a0d140168277093a137c1d9835915a5058e4dd8acf068616f41a2894b036600c402681cb12761e544ad895f02c62b44038837915a5072e56a8acf06322b2c1208345015a175c26f81b3159e2b2c56a824106320d142de802d09be0d6456941b380360db44f141a595aa2b2c2eb819f04822b3c13c82dd09f227ca0cfcacf001e2b545658ad3159e2b34196831903be06bc0d981cb084a026c3cd415989a605620b8c9d3070d05b6494876e827f1ea449c86b28203086456640ef85de060463b40bd8cd2242a03fc30305e1)) (q (ReplayFast.packedGroup 6 0xbcc1e985370f2e1544148846b0f5219bc49c88190436024a05acacb06e6011c4858ac91a0219ec094841d044a0b4c2d78acd034e0cac7898acf1cca39e456a84650002385471483d309ae38741998e6d1dca06542a783a705e6061475140938a6607ca03bcad100ee2b4c565818b0bbe2b242b58acd03560c0c11d870f07de150405a407791de31dc09d8ac70e2232340848315159234041ed843b0016363448580b7025219ec1008acd03822b4c2b58e65159e184c0d5818703ba09140cf8379072e0b4c148840d1dca0d5427085cd0db2081437f8055076e0a5c0498077076a11421aace2912b21b147518e65159e3bd456984ef0e4638541e98115078d0a464778ad513a61b1453f8551105a221c246866f02b509164778ad513a62b1c36289310f7a22ac3a780d51022259c4d0873f0dfa114c44a845b027e0d7c1c54201959a2b3c569839d073e183456485550bea2b2456681c105220c0c411820100760d52028c39d071e061c02841b193a6220c5158927134a15143d68474830f13c40c38245036101463ee8051020d0d76082843e82bf103c714405f959e12dc04e8ac90606184c1bc8577072a134c2938983090a024c3fd838d013e017c083866302bd0ac6563868705620aec1ae44a38d4e13a205fc02f085e02fa1edcc7703020f6a24bce7905c219721ebc30b07ad11f6391870888cb274c03e430b98ee2b1c646871106150dfe73c847c81572b5405584a2825b1d9409642939596006c1bf411994ee274c3d28465148a290451585450526249413186c311d21c7412880d9002219344da81190fe2192c4a08661021a1d84256443f8fde068c12dcee5074d01be56a892704b601bc4358a45045a215c570436b8bbe15a41bc802f06d506867378e79068e19740d0442986022b520d0c1a90abe15840d181a0874f3ba4260850909563bd4262426b9dea0e9a0d0c19d0341031e54880c7045602ae5da849680bb2b4c2ef82bb124e09ac02e80aa875b249c2a080aa874f248477284fa861328ac56a89d30526249421441a1924206820bccacd0c1a05e20a5cad502960c221c2cd6118ee3234151854c861b0a8c6b4409b959a0cb40c2809b0f35081e24f843f025907d656a8a7f0a1a20dc25640ab95a6177c1bc86bd0ad226940fa8385061a038c270871f017e02ac01785df075a0e9c0c482068aa32b544168a7f0cd62642150c9d3054215422a9cad306f215dc271417d865605f2274c69b0e7613a22a8c14105dd153e73c82e10d0515366b481da8a8f14643f744798b6a11e2283c9270a0d13362218ee50ed6133228fc53b00fa147c5b3837515a515163d7892b143114ee27c89d306ea2b4a209c56113990c6e56687a50826214418d890e8a330b84482444f85c216c2225c3790a3102e613f844f0172112a29ccd8b080a18aa287c8210ed2143a280c8150a0110b65638711191a31dc6a98109085914de68082a31a9608a229ac9bb0c95147e191892705250eee0ef87a50a3e10d20e2c1c5096e12ca0cbc19707750fbe565832b06fd0eae1f7810a82b315dc02a83ab02b114c62ef823b0656062c15488fa8a4f069c1ca805501da1a3a016c02d03fd066e4b2819a83ff1e940ff4433907e10ca292c9bb09dd147e424840089b32b343b18100862710c411d84408623049c00542cf959a23941678311062613620b6c7b302da07f2214c3611256031a1e3ce6d06850d7670a83c683a703a421440a1858a06da00fcc7706ba2b1a00ecacb065a08ec00e801f03a62c9c050451b92ba26ec08081df1092260228cc0ad080d0db663b836d158d0c5e6a583bd1aa6344c5648d01043e0c5a28ac91f0929144624a8935115d142e6a582b511e62084333871b05391286053830312650d766468711004d045e139835d022d036e15080da87af142c1eb43e38b7a1754210889c87af344c28841439dd60f5a03dc607136e1b44472807b136e1b443e7883d1076265c3ca895b0f2218c40a1870d0f7501ee2b784a108da1e7c3c883e300f61bdc383878e89b31e7c25044779e161362233c2730e36119a21cc4150c1a10e2233c273022e199c47e88f287af3bd42f18ef91e1a11dc0b583d708cd0f7656582ad1ac2352c63b86e907b9144e680830a8a23235448e86e88a1f352c6898821123a0662285c7690dd1103e15d8e14870f2b34181823b065a17943ee82f4834306842634229881e34040a441f98c16274c54881f90f421ea411487c50946031c422892f0bf627a43ed41f993a6291c4258387126a24bc063822b045207e428645099dea178a0bccacd060605e2207c40f062d13f64ae87b88687387473c834306660b8411e8e8106821fbc27e450794ca1b3a18bcd5f1ad22b2c04b8963062d141656a89670a6d13f63b587cd09f73c2c7748ef909b1131677c816b1e1a131226cc4bb13ad132e73c82e10995063626c860503190c2656a8a9106122b52004ca8d00110c264ae8308899716bc26544dd937a1b1433643358afa0cd426e43c19e260f02277c6c50ea91396772867889ab0ad478344d18db6052a265c3410995132617085b1120a065426444c78956131a087c34d02d5042608486ed021d1336785816b07820d32265c65d0993173c3f784ab0ed6131e0b58f0b098b0f04233419d9d2e0672261c5651e1106860d085dc8983068477e44bb8f0a) (q (ReplayFast.packedGroup 6 0x31dc09d8d4b0622049c07786690b4a115400d8e290b560b4c2d78711191a34040a4812915923a8c77a846709ae254424b843f05e60f4c2858ee50995017e5658d6105ce0ab45648d01085a1d940a4830b06b6208405b8093044a125c16985af00be0014567839315a6177c1bc88e9158e1b0c1ce8569072e17947728107039206e40ee867702b62044375835509c2229405286fe80bf3c4c0d882ed06b901766c581df0a2e11841408ac91a0203bc00d884905ce10b409480bd1c5205b4485822907ba16ac4ac83d31c3e06dc169833305e60dfc0d485af1242068c0a140299cca385463b813b158e25346a58311024e1e943618acf0f8603bc33485a508aa006c71485ab05a622dc6808ac9107e001456884bf13a62b4c1bc88e9073a0e5c4bc80291dca01746af85df0bca0e4c3b28107007606e44e781bd07be02941d0405d9c523854563871118ee32346a5814902523a8c5688e65159e3bd456984670616135c28783d306aa39b44d989bf094e0d0a014c3970ad22b3c1ce8ac906f2184c0c381dd0512106c123808d0ebe020444b80af013e1ad403b401b91d21b0c4b687010e9d005656a8ac70026253456889d30f4a2b3c47486c315a610541ca84d3002a017456a8ad3159e004c00a84d3072a105425b8ad113a61e941bc826905da0b9416d82d105d600a40098ad5159e2b1c4a68ad115a6005417689d300fa3c4c25b809d09a60e5420a8c770276352c09387a506f211543888c8d1dea2b24680805f01de19a4772801b1abe177c096876503961f5200dcacf05c239e47328e291c2a04ec6a583110b4a16ac16985af1a26052409484670a26135c287895107a6125c73681950a9e020c3b581b70bc6006c2634029852600bc1fe852f07e200a202ec1df0a2e11841dd828115920c6412188490e262b2c1a284ad0faa14bc183401b9e063c1415a8a01032d00561ca8415096e2b1c4a687a511d210f41408ac91596134c20a87a506f214fc0ff82430e260c64377834505860daa009cad118ee04ec00a83bd062a3234563871105d210ec0058d8d121602dc689836d159e0b847328e7915aa004c06b822505a616bc02e8f1300363a8c04984650002038202ecac900363a8c0098acb1dca2b3c1708e791cca31dc09d8015077a0c546468ac70e220ba421d800b1b1a242c05b808b033e0b4c2d783411ac235a46898ef515aa076c04984970fde1dac68080a1159a06d45698379158e0eb402e8303041d02861e982f3028609ac050837e81af35846b48acb083a025c05a849f0ce20aca050c2b505ad022e0098acb1dca0e5c5698569158e006c3628ea3191a1c4463b801505d235846b485df02760ef418a843b0016363448580b71a262b3c1708e651cf22b5415d8931111e1ef470a80e31592340418f855503b60ce41698751068e387427985af046e125c1a081550fde09ac15882f28037022c78980131ac22b2c56a8c77027600541de8315191a2b1c38882e90876002c6c6890b016e344c1b68acf05c2399473c8ad300361f9c11b84650002107470a83d31c52067c4ac8e1d066639b4169854f0b5e068c04181b702aa3402045cacf159a004c56580758c1a2b4c1ce83790ad2183c20b4013959e0b8473c8e651b1a31dc09d8015077a0c546468ac70e220ba421d890b001602dc689836d00ea02d411282d30b5e2b540098105158e2b5400a801301163a8c5698acf00ea0de463b813b077a0c54646871105d210ec0058d8d121602dc689836d159a0b847328e791dea15a41cb8ac91a0214dc0da85550606024c112849705a61fbc2d781a301422b1c36289a50e560c3c1158927158e1b144d2872b09de0c3c02d82f7067a05043bc80d7077e07c2050c3d305e624847728e2912b2352c7328acf1cf23bd45698e1507a639b4179834302860ad4050837e820b3a8c04580931e261194070c49706b902d66a58ac70e22323463b82291591022e36288ef148e26f429080d50e9e22ac1d486fd027d004e5698015159e2b5403a837908aa352c63b813b077a0c546468ac70e220ba421d800b1b1a242c05b8d1306da2b341708e651cf2134c0458acf0ad20e743068417002613c42a58ac881173c4c23280011c2a38a40cf84d705a625442d784971592340429b83d31cda153c0d18083036e14741eb82071abd020e73c8e651cda3a0456782e10abe067412d40758cd62b544168a7f11de274c63b813b002a0ef418a8c8d158e1c44174843b0016363448580b71a262b3456782e11cca39e4569888700ea2b3c5638ad315aa20b44e98a7f110e038447786c50aa2261c337872d015e0de437740759d461b142a881211592340439587a90cde206470a8697063e0b4c1bc85af0522121447e82b90126125c03a8f130002041421f407595922b4c2b48397036a15544e781bd00ea138c04580828127108c0af834680ef25f41d5401595a201dc563871118ee32340848d8d159e0b847328e79027602d463b813b158e1c446468109062a2b3c5668077159234041ed843b0016363448580b70252069c56a89d31e260b847328e7915a6119400086c51c2a38a40cf84d708aa0de416989510b5e125c0498ad315aa00042bb8379158e1b1456481a713a62b3c1ca82f100be25cc33b8203042629fc2a8882d0522221c3d48939002a20640ee855310ba020a049cea3087e) (ReplayFast.packedGroup 6 0x1cd200cc01315aa00644ae8ac7005e24ec4dd8794805f017422a8e651b1a31dc09d80591a96049c68081810cd2242c714801915aa2b4402f84651c2a135c4a88f13017a16ac1698d53159a2b3c02882ad0476015c1968ee51d463bd4569802f15aa004c4ae8ac7152202ac2ca89bb0f2900be6b08d69012e0f4c736802f0992233c781405f80b22b345648303159e01443b28ad515a2274c11d8057065a0174009801912ba2b4c5638397074615541c382f506c601b41e7844102160d7c0d6801c805f13247818f0506f2137c4e1802f0a5901660098ad5003225745688a7f158e27643828839106e1fe44b8879480af01747728ad1003239945678d8d1592340402c8ac70026006402b8ad080b33bd47518455158e004c56a83f91c2a38a463b813b191a0ef418a83db0876242c26b89510c3a02d41e98e6d0a321fbc3b5800b04da16ac169844f068225744dd86c51332269c4d0880b00121b6c49b805907ba06dc209843f1dd23c4c77c897908ee045425388e30e45015e56a86c510161b6c49b805680bb004c56a801909fa2b1a02cc0c715a9015e56a886702a61802028c01915a22b1c56a801315962a444ae80ab1086211436287f9101500665688ac900322b3402e832d00ae01440748acf096e2b4c56a876503c2026c02c87ab07360d8c23280b307a218bc00e81bc80bb2b2c56480598026015c028801915a62b545488acd13a603a4567839509b600cc4ae8309035a02ac1af82431086211402c88451086090c4e98acd080207e443a40598c5e017430285f9072a0c0c56784b70ff212a41b0806310ba10c4085805902ee1d4c0d78283011a041c15b875680bb07140d7885480af2b2456a801300a2274c5668a7f13b220b4565801904860e544ae8ad3093220e40fa8837159e1fe41b0885d0ffe136c5658379015a01e4203405180322b3c21c8acc80332b24563801300ae2b4402f805115aa0c0456789d300ba2b345698765072a2b3c25b841509a61f9c1d9806f037a042c2bc83d103de01043ff837b06c6012c146855d0f42041c00c836080df0e541bc84d30fce00bc37f405f95a201745668075159d01760098ad51376002456386c512ba274c5668ad315962a4447786b1035a02ac39989ef14ee090c2ca873f0e4a0d84564860d002a20340bc405795a22b1c009805d158e2b3c009805700ea2b3202ecad513b220dc4e98a7f02a625744dd86c50e0a1fe40048a8706c226745128a291342084434e88c911c6193406c85350cde03e408680f30a01015e56a8153159603140a54051959e12dc028809d15a22b340098ad315aa2b1c4e9868d15962b243b283950fce01d4180893102160d8442e87fe80a301445658ad5158e004c0a98acf159a015c03a8ace80af2b445238675096e2b544ec82a113a629fc41b839508022b244ae8705028225d43b983ff01a10146563868d002500fe3cd81ec80530de4269894f0c85006e1bc84d302b900561cb893c80272b4c5678013024a357c565845505c2399473c8ef515aa31dc09d8ac7002a20fc472801b1a962b44093831100523c4c3d2885113a606cc4f9807d0da2231c71484371c2a2b2468083191a260ef410f82e31aa616946b485ab08ce0b4c26b85af12a2125c01f8ac909be2b3c25b8415073202741a782e505d6100c0bb8089050900fe751843f05e60f4c2858ee5099500a600d8125159620fc5638851072e15a41ce88e5107e137c1bc8ac7071e1b440e38ac90aaa00cc31987f50cc6041c3d286d502e619642fb8603050a04e415b886f07ea291c02b401b824a2b2c3398ac6802b36345698acf0026049422a82e11cca39e456a8c7702760054789801b1a962b44093831113a600a456a801500362b444e98c770276352c18881271e2636345698acf002604946af84df08aa0b847328e791dea12dc20a809d069e000403e8237080638a421b862f1c2a1e2c68983bd09e609b401f8d530b56242c6b482d3012e16bc1e981a1036e1ba4479821f1a0100a6751800100fa38a421b8e15077a09b417185ab12160b4c26b85af12a2125c21f82f307a60c5a00dc01515a62b3c0098ad1158e2b540928acb008a1b1441688ef09be0de453f850513a60e2433587210d6e05043f58887142e0d845478a8901ce27e41d0857914521a740578135019e1ce200acacd15a62b3c0098ad5158e10e456880150576274c567839d071e071c56384390d8a049456588ef09be058c3de89311022259c4b4889515920d3c1d981410aae25e41828051021608bc4004015872e15a41ce8acd09be0de41a8886f0fee0df433183fb027a04c409a81eb05ea0e842e582fc80272b54567801308aa23a456386c30e2232341708e651cf23bd463b813b129a1e946a58127002a3a8c02e80151d4631dc09d8ac700262b544a68d4b0622049c5688acf0d861c4464682e11cca39e402f8013158e2b544a68ad1002a12fc75189d318ee04ec6a58311024e1e9456784550d861c4464682e11cca39e477a8ad3107e1f0c5648d01116e03bc0a4806f0cd238542d2801b1c5216ac16985af00523c4c03b8d5f055a09cc26b8951092e10fc17983d31042020415a82df1a2615dc30b8531034e062c0fb84f281033b94265407795aa004c00a87a5158e253456889d30d862b3c41f84bf0f8622dc03780291e260b8473c8e651c2a)))) (q (q (ReplayFast.packedGroup 6 0xcc0108ad0806700540068acf00ba01a4569803315a210642e980011592097412b804c80670cdc0614019802a0034567805d00d2074c5698ac715a2092400c895d09fa019401989d3107e01dc031403390ea09242de8425159201b401983030b2206bc3cd87dd0386097c042808d049e04cc08f81bd04fa04dc03881d5039e0dbc1294019849202a400c81a480e700cc3cd859080d300541668ac680bb0174564406393a6257436884bf0f4a03fc4fc805080bb00540068ad3159e018c02e859d0b36109456581d900e90176569800d159e00542ce858f0b3e017403185f30bfe0134034802115a1013601984250d4a02a43c184df06f21e6c083848508fe120c24e81bd021608c4026804100e60fac0a6845680d300540068ad3159e01a456580630b3610942ce81d900ea2b2203bca77150e29d203ac03311fe041a034cac9001a2b3c00a859d0b3e0174569842500c62b444e9860b0606163c2f985ff00d200cc563838f020e044c0b9891301321abc07e801c80db0c0c35d8753011a1e6a034c3030066109435280a90f06137c23f84830f36041c2428173093a042c1ac8041046200dc0fd4065948a12d2031c015158e19545698acf002a0034191806500c62b344ae8ac70da22b444e987a513f203fc00889bb0bdd004656686d1097e2574429846d11d6236c126801080c7003400a858f0b3601742cf8323158e0b340478acb15a22b342c48acf15a617c42fe84db072a18bc56483b11372018c2014065958e04941668aca80bb2b4400a800d06462b1c034801500ba2b1c56686d102f5017600a800d06462b1c568806915a20054006859f0b1e166c2c48acf158e2b34564805d09fa12dc1ca8a47059a21f43d2845d1596023c3ff806480d3182c27e800080cb10c41d8810a80bb2b3c5698015158e04941668aca80a716f403f842709250056567800d08322b1c5678ad3002a00342de88dd092500f6418879c805b19ac3658721003b26ec47786c50d6227b43ce866f01461b0200acad3159e00545648033071e0a2a00ac015158e2b343d28862802b00345678ad3158e237400a8acb003a2b24019803d0b2e23fc0e1401d802a2b1c566802d159100560068015159e16f45698ac900660072021c9a5008500f62de877f03b2185200ec38f0079005602e800d158e237400e8acf0b7a2b4c566885111ca1e9441e8069059e1b445648349002a0e8c2a489790d760194085401580ba11545638acd10a220ec00e80691cca20f41678e151c52362c63b813b1a96049c68081810cd2242c26b8951062209b42d582d30f4a1b443dd87f913da1c046a989a1116e03d47518ad1159e3c4c4258a45094e005421b8ad2802b344c10f8053158e2b3436888e51b16005420688651a4e26ec3f1873880a7113c77a83d300a501963da806480d3003402e86070be217f45698395159e00342de8ac711ba2b343d286d106922b240308ad11206212c2bc837910dd018615b89b902ee0a0a02ec00d158e00745678ad115a6291c20c805f159a01743d28acb06d2248a02fc6090c1626b43dc8061016501765638acd00f6004a02cc42703b1014e73685190fde0e44266401d95922b4c0068acf0ba62b1c46e82dd09ee2b4429d841900d2049405484df06f20794565861500a600cc56680130da20fa43ec8382803318540198ac8802b362c63b831680271e9424a892f0a222b32006c013001a2b1c00a8ad10032270456a86d108d225744dd82751342269c5678787159623a400e8013158e006400686d115aa26ec4ae85ee803b02ac5468a87159218cc4e987a502022134028823b076200744fc40518f4a0044465401d872e09ba006cacf1592014400c8ad100262b4c02c862f00be2b2c00682430bbe21cc26d844a801b016400a801300322b440068ad5072a014402f8ad3003a2b2c3178ac710a6177c02e81830531007656584db0c5e00743b281bd0216018e37f891107b1017e56a895d0175016600c800d0f4a02cc568405195922b1c009801915a2003436188e90f4a2b5402880130032005456889c115962b4c3b2805d15a62b1c0098019002a2b44006805f00c61e9456a89d3072a270456587650ffe14bc037405183be10d428b8849116e016436187a515aa274c4fc89bb00120142031c7a515aa274c25781190e56098c286405f91d21b0c3d28ad513a6125433281710cea27144978935144a1cc413182510a19014656a84bf00a2260202cc95d15a901464d08ae104220882006cac900be005456a8ad300322b2c4748ac70d8615a41cf84b700c601b400682431092211c02c80150032004c5698ac7014e183417d832f064210a43b283030c1a048c2aa839f096e10c4137882b010e1704028870300e901662458319068a0164568801900262b4c56a8ac701b601ba02cc7e704dd00360368063003223a456386c3002a048c02f8acb15a615a41cf84b715a2004c56a843509d604bc0d983c504761d944e9895d05f62134286832f13720ec4415805904de0dbc1b2887d001a0fca03ac03b046901b62aa839f0ffe2b1c214801280c71e9400c405f95a200640098ad512ba02ea02ec4b70fce03da02cc35f04f2023411f80b8802b004c00c848115a100361ca8555002a0144278803b001a0f7c1ea405788460d1c71482ef1c2901463fa8014805f3c0c782867d1402) (ReplayFast.packedGroup 6 0x274c2ce85890b36163c0118ac70d8a15dc095814f085e08241098031019e24ec00cc99700320d82018c57712e601541fb8030815301ec783808102d501562bb897305f2077402a83ae8143020403d816a810b0214045807b031e020477284c2811300345678ad30046182c212808909ee105a044c00d0046182c567821915a5010e2e788e10ed63a0404387cd00f619e40c7803f9e0e0202016c651021a1ddc43c402380260b34563402185c2123a009cac7159e004c569800d0ba6237413b401d8d8a2b1a009c00d15a62b3c00984ed0c122204121837480272b445648ac700220034009860b003a00b402f86c518ee1c4464688ef0a6a008c33b8acf0b7a17cc2ff8b3d15a60c0c01f80610ba610641bc82dd004201ac27b8d8d080a23f43d280711a0211bc0b2824f0556344a01fc011158e0034009860b003a399422a86c50086385402f8e2911de14d401f80a109ae25447518acf0cfe029422a8011158e0034009860b003a399436280431c2a017c7148acf11de036463b813b077a0c54005803f0b4a16ac29a8709167a022403240a591c2151a050cac70e22323463b890b1b1a19cc6a58d01013b04a40a48117123a09ca044cac7121636343398d4b001a16f40088711191a31dc20c806b11fa34040948149022d019633f88e109ae028c28c8068807f31dc09d8ac70e2232341de831500ca340200ecac9001a2b4c56785d300262cf4305851f1c2a3b9420c85bd002223bc56386c51d461c446468ef518ee007401f876b0fde125c0448d8d0ce6352c68080a918ee352c5638711191a34040a4812902760ef418a866905da38a422a867b022e135c732895081132b3c00680130c163a8c7728ef5007e1dac3f78497003a2cf428f8e1508aa31dc09d8ac700221c4464683bd062a00840508e651c52254405284d6807f00740068ad3159e174c0098b3d05ba13dc305851f1c2a3b9420c8e790b7a00444778ac70d8a3a8c212845518ee04ec3888c8d077a0c540058ef5007e3634202867305da352c6808e290cd204a40a485a50b5602a46a582e108aa19ec14481170726135c6af80750a160d04044403f803a004c181800d167a182c567851f1c2a2b4c772837908320b8473c8ea30be6109422a8c7702762b1c00883bd062a002c77a826d0042111c339809d0142025c0078d131cca38a41b685ab057a0d042f1807f02d60d340438f031e0a0e0415a852911ae357c0bf8393028e00fa054cd13033201ac47e823713521a52010cac700221c446468c77004204a4680401d801a004c59e860b159e147c70a8ea318ee04ec56380110e2232341de8315015236343398d4b1a0219a40948149003a1fbc24b80ab0145007600680130c1602a46c682ed1c52115459e8acf0a3e385463b813b158e0ef418a800b0ce6352c33485a50b5619fc77282e11cf23a8c77a8e65003902ae1398963022d02a60068013167a182c567851f1c2a3a8c63b813b158e00443888c8d077a0c5405487ef092e029405140a998ee04ec1de8315001600340098b3d0c162b3c28f8e1504da3b941708e791d46115477a80a91a9639940508e290b5619fc00e40a9959e004c7728ef50ed631dc09d8ac700220ef418a800b001a2cf4305851f1c2a09b41708e7911de3a8c22a866912160c7c18e80750682027c2f187cd00fe3a040b5834d010e3c0c782867d14021374714867f1cca2382052c90b00ca3402051ce65068d007615e88e100390286008800d159e004c56985d308320de459e851f158e19cc007866b060614ec2de88ef0d8a1ec406a816312621ca405787a306c211c4127855d07ca117c145409d8026069c56985770606003456785d3167a0b7427b853b06f22b1c30586c5084a19cc007828903da044410a8721019e0d8400c899680d33bd417080691dca068c04e405786821fbc04e40518fde104c04f401d86823a0405140139b1631dc09d8ac700221c4464683bd062a12f46a58669121602f456686c31a0204a40288225159e2b4422a8ef505c239940508ea300262b1c46e800c802714ec772885100261e9418d80570fb2034c41d8e291c2a123c00e867f068239e424b88e11d021fbc051c7cd013d02865698379001a2b3c56384bd159a1b0c56485bd15a20e5426985f10bfa028427c859900261e941a4806107e6240c1c140a195a6003456388dd06e9027e49085e300fe05ac1a684e5011502262f180888043352c0108ac8809f013c067409d8ed612ec044c089010e043a04dc199058a387c0b0409987762b32049c4331599023e2ba832f0319022e78683c081133c2c1b840879e160f02042ceeb1df1020e70f832681033c4c231407f9e26110a03dcf130ae101e619d84b880eb25ac2d74073867616ba034c96b0b610196151843a80c723e47374021804208a202ec24107c5016628d8acc80a314dc564404d82fa2b2a019c1ff159900264e3800880430ef41ab401981962b3a008c01915962b3c0068ad3002210641b4401195a20044564401593a61b4425f826301fe01dc028401195a600645658acf024a003402e80110482109402c84a100e500465648ac7001a005400c8acf13a62b344f984650caa2b2c56982410baa21cc2de87a513f21b4412c8125076200440de839507b2100a008c0ff002226ec2f7401980322b4c0068069047a2b3a00cc019002a)) (q (ReplayFast.packedGroup 6 0x54c26880390db61e744d389a115a220dc3d0895d0012054c362854313f2268c03b813904221a7446488e30c7a193414d87d708f50056569800d000e2b2c2ea8011158e2b441208015004223a436187a5003e005c2f885fd16be11cc3798319159200cc33a89c5148e099424a85150c5202bc356893b125e24d40b4833f06a60aa415380fb10ba1fb4404818b12f6088c105821703e61e9c30f803b04c209c40858615012a14f424d83d080672b1c00f800d002e2b2401086c311d21e942398319002a17f42f889bb096212945678395001a001c565824115a200445698ac7082216f421284f909ee018403e83d903de250c33b804b089208e200bc0071ac231dc5638011077a352c327813b062a092c56582ad04e600842228e150f4a2b440598e2909ae2b3c22a86c311d2036429a8709001602dc0cf8e651d46005477a8ee5002e19fc410830b1a0100c633f80a500c9007e00a8007159600341208ad30baa007c4a48ace803f001c56580151dca2b1c00880210d8623a406c87a518ee04ec1de83150496002c6b08d4b0c9e0ab413980b715a23bd47518445016614d45678e651c2a38a40cf870909ae115400b867f1042007a010c01518ee04ec5638011077a0c54003824b001635846a5864f15960ab413980b715a2003477a8acd1b1a025c11280310c16017c2928ea31c5238545678e6508aa108c33f802111c214643f781a300a206dc374801e806300540068007159609045698acf001e226427a8053159100565688007159600345698ac713a60054018860b0be217f42c48acd0f4a23a43618ac9072a10d423982c903be02644248319095a00ac567403195a2274c01889f3006500ae12084b7068a252c1ec83d112860d9c3ff885d0ab20ca41e189cb099e139c01581ee80672b444e980310f4a00541ca8ac7002223a4361800d000e2b2c1208ad30baa11945648acf0b7a18d41d88033014e0c0c047811d0482108425b85bd00c212cc18983d9099e15644a182a5139609fc0eb808d006a0172019c0590066136418c87010a660e0c1a2864d0ffe19dc1d54031802a001c5658acd001a2b4c2ea8acf0c6a109427b8416802b00440048ad118ee04ec5638711191a0ef418a80070496002c6b08d4b0c9e2b2c1568273016e3bd4751803909fa1b6c3628465134e2684714819f159e39944058e1508aa24dc26b8951004e208433f88e1004214643f781a30062173c00a8d8d0dd206dc2098921010e01ec0b580811e0e3b9433c401592ba274c3d289f9002900c64dd86c502ae129c31e88e30d5211f2011c2e10f9a19e473c84230abe125c2b189570986008a016c2e10f9a19e473c8e6506fe108c2af84c3092e255c011c76b0037178c04580a080332b4c0ac81e30256006a00bc44d11c2008428c805680270b8404d8e7903a2153c740876b033a178c33c80850116051403d8017031e13cc01f4007801a2b4c0098acf000e08f456687a50125001e563801101121b1400980070d6200e454886db1376202c4d38595126e23bc31e8009051e1bf40cd86450d6e05043bd877910f2040c56889f90d39001e5688ad3001a00440098ac70d8a0de44778acf0832174c01189d3003226fc4d9871f0d6a02bc241847f090e00c44168a7f008a19ac251872106c228a45128ac90cbe095c00380cf0cee1cdc409873d0d3a116c16089fd005900c65648ad3001a2b3c01182490b7a10940368ac700262b3c04480110d8a1194006841915a6174c024837900321ad427086811cca0f2c4d4810b0082008c181825700622b4c0068acf0046106427083cb0ba626a41bc804f0216184a018cd131dca352c23f84831c2a274c22a8e2911de3a8c3888c8d1dea31dc680809d0d2e19dc06783f100e215d401b87ab079100665648ef5002223bc56380890d8a1a54567800d0046004c01882491dca3a8c73280491c5211542328e1518ee1c446468d4b0032344c2de841900d60274680403191de1b14022866b0e4202a44c9401980462b243098023001a092456785bd0026022456386c500922b4c2e98031066a04ac4e984250832095c0d389b900aa24ec00c40318112004c56380110d8a00c435880391376202c2ca893715a2274c205863d00120a3c128819b015500c60188ad0815705044fc404f8aee013a024c7bd14ca1d6a018c00d004617cc009859d0b36163c0448acf00222b4c56389d306f223bc018882d14fe0114335872106c228a4512804909c226fc4d9871f0d6a197c241847f000e0afc14a822680931b1405487e48063004c04480011c52119470a801111de2b4c1bc8acf001a109422a89d3004617cc2ff859d0b3e16242c78ac70d8a3a8c3888c8d1dea31dc6a580311a2602ac5a680371cca2b24680806d00d63b9404e86950d2e13844d486b50cee0124241847f00e2010411887ab03e502ae0098089000239940188d131a9638a42328e15002223bc5678ad3001a109422a859d0b3e16240118ac70d8a3a8c3888c8d1dea31dc5648d0100da01ac0de8ee5013a1a5434b84e111e1001e4e98361144a28a42bc84571096001c3d4822d0eb902a64cb896703fa05044e8409d82760ef418a800b0cd216942d582e11cf20af41a0829d013a23f42e784d70332254433f849711c21fbc740876b0f9a021c33c80a88063004c044800115a60de4567800d084a) (q (ReplayFast.packedGroup 6 0x3b940108ea305c22b4400080b31c52358463b8c8d077a00246a5864f02760c5412582ad04e6147c70a84d71cf2002c05b819f08aa01d41a0837902fe175416e8ef506162084051867f092e1fbc04f876b0f9a178c740807f00c605ac0db834d07ba021c6c68d8b1e063c1416d85ff0be6140c1f08522804331dc09d8ac7002232341de8315000e092c0058d610012352c3278acb055a09cc05b800d04822b3c2de83b1003e2b4c2ea800305ba3b9456882e1000239e477a860b159a362c47486c3012e3404239822507ba0c640418021068a01cc078844d092e06540118ac70d8623a4006800308322b4c0038acb0baa3c0c27f806f0cea00a424a40238b9e01fc0b5834d010e1dac2a780630166147c0db4009959e007c5638ee515a2000443180b31cca3404002cad3000600342ff85f3000e2b2c2ea841909220de40bf801d000a109422a8e290c163a8c1708e7918ee04ec56380110e2232341de83150496002c77a8009004602dc0cf842312b20af424b83410fde027c03487cd1e063c141c0829d0f123a04294814705fe238433f8e1504f6037420f88bc804704a46b08acb077a10740a88d8d0812344a010c8ed07ce38a428a8e14803f00340008ac7000e2b2c0088241000639e463b813b0e2232341de8315049635840058589159e0b8400f8d4b15a20ec4156864f04e602dc010801f15a22b1c006800715960904567853b00021624569860b0be217f41ca8acd11d21b0c42982c90a2e02640ef8849063212b401540219d4600542328e29033e385422a84d7004e01d4410867f0146125c3f781a30042362c37481b71cca018c2b080188043000c1708ac7001a004400a84551cf2001c6b08c770e2232341de8d4b0c9e04ec18a824b15960ab4139800b016e067c7148ad108ca385426b80750b3611ac01388210146125c75187ef034619fc689859d15a60de40bf85ff0be6007473288e11d0200640db811b1a01007e0018acf05c20004006859b0b3a39e456980071596175463b813b158e00443888c8d077a0c541258d6110c6253430585ff0be6363475180151216011c714819f08aa0de4235849102fe344c1b68e65057a007400f8ad300062b1c006860b06f21b142cd859d000e2b2c2ea850704f61cac49389a500b60c3c20f82f705b224343cc8579017d007e20e8e15084619fc24b88e10fde3a040d18019036e0554680401d846608dc00dc1670321006677a8e651dca008a000c001001a001c5658acf083218da009c32f01910016002800e80032b440098003000100563628048802700340038acb00062b1c009894d07da00545648acf002f2b4c1bc84d3083e175421586a3084a095c0bf841709061e6c27b856d0e92115a00acad100062b24569837900262b1c1f6800d000e2b2c12085d5159e109420c825702fe0054689818b065615dc095804d004a154c0e681bb0182087200acac7000e2b2c0088003159e3b9477a8ea318ee04ec3888c8d077a0c541258013129a36344858e291106385426b84551cca254473c82e10cba1fbc3b58047033e01d41a08d611a020e1433f88e11d0200543e681b70cf2055426a801a802700340038acb0482004c569800d000e2b2c2ea8277159d004e56880030002001c565800d15a6000c00f842b1dca2b4463b813b158e00443888c8d077a0c54125800b1ac2352c32782ad04e602dc73c85d51dea38a400c819f08aa007426983791336344c013882112b2004c569800d000e2b2c2ea8241003e005c5674013959a362c0ef84350dd2340442484ad11da38540db844d00f2018c74082cb032a2b3c73282070326004a00fc0071ac231dc56380110e2232341de8d4b0c9e04ec18a824b15960ab41398ad11106385400180011c52135c22a800b016e067c7518ac91cf23bd45678e6505c2254477282bd0cba0d043f7876b1a020c2c410867f11c23a0400a87cd036e19e41ee801b0a723c1c68982b50235005e3c9842509ee105a00acacf1dca00b2001c00315a1002609d83bd062a092c6b08129061a1164143827280072b3c0068009000e2b2c00a80df04aa000c569860b084a226427b841680132b3c563801500221b14569800d000e000c4a683011592002406c8535158e001c00a894d15a600340018acd084a182c4e98a7f002e13dc20b4017959a095c5658425096e1084047860b04aa0e542ea8479002e0c8438183d106ce0e6420b82d50e8e1df40ba4017959a0e54565820d01d61fa43cd81890e8e05bc39783b903d2079c45a4009959a095c21284b708422b2c047860b04aa0e542ea8331041a03ac07687e90f3618540c487470e5e11e414f83b903d2079c15783cc80072b4400480071596003400a80df04aa2b1c5678ad30baa000c02f82c711322b244f984f5001e014a001c01113762b1c3628015003e004456380070e22363400183851a01000e0088ac718ee04ec1de8315000e092c485801501be26ec36280171e063c1433e8a01069618f405780e515a63c0c782852b000e2b2c00682550baa0044563833116ee00bc0018324802f38a456385251c2a115463b813b077a0c54003824b001616942d580091cca005c567401f91d206fc06687a5003e20c404887f913a1007e4dd86c5037e033401e401789ae254475180308013001c565800d002a004406f8255158e26ec3628ad30baa) (ReplayFast.packedGroup 4 0x569800d000e2b2c0008377159d0006569800d000e2b2c2ea800300021e943d58ac9159a0954567841904ae0024007800b0bfe004c00087a5159a0034005860b00062b3c00380091dca2b445648c77158e004438883bd0276363402383150496242c6808ef5070a089400286c51d460b8473c8675126226f44558267134e268470a8e65063a0af41d28341092e1fbc3b585e300fe05ac1a680b1010d00167328004802716f418182dd0726078403384f706420de40f2803502fe006c4a1400b95a600345678007159600043d28acd00121754244400980021e945668ac9001a2b3c12b800305c210640038c77158e00443888c8d077a04ec6c68047062a092c4858d010f421ea473c8ad3159617546b08385044a002475182f7002a3854714831d0cfe11541bc849100e611340bf84970fde068c005801d0026166c2358d1302aa06dc0318e810031004e569800d000e2b2c00180010f4a2b34563801115922b3c0048015001636343888d01070a31dc09d83bd062a092c48587a10f520bdc70a831d05c239e402382251c5219fc0398455089a125c75187ef034610641bc817f04ae09543d58ef50b8a1e247728e650085002e2ba801280132b34305801680032b246808ad3001a000c5678419003e001c56580110482))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840081000000000900080000000000000100080a0000020000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840081000000000900080000000000000100080a0000020000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840081000000000900080000000000000100080a0000020000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 77, 79, 87, 100, 159, 172, 175, 212, 219, 230, 235, 250] 0x4000840081000000000900080000000000000100080a0000020000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
