import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee19c31827) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd4da2246)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xecdd2254)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6989b)) (.fork (leaf 0xda1ac2682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11018f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da394628a5)) (.fork (leaf 0x1021e434859) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11f88e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfbdf03de)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c63857)) (.fork (leaf 0xe21a433849) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x126645274))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xcd593242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x101dfc260)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xa213c2684b)) (.fork (leaf 0x15629451883) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd85a9248)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb956b236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x10ea1b)) (.fork (leaf 0x1422644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf05d9256)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xde1ac3384f) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394668c5)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc024e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x120890)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61b435863) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023c4768d1)) (.fork (leaf 0x10e18d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12689c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e63ac71863)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e88c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x79072)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf85e925a)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xea1cc31833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb155b2b4)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148860))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1298a2)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2022043f87d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd159b244)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x103e003fe)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1c22844e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc29833) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13225c4a889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xee5d53a8)) (leaf 0x1da374668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b634c6589b)) (.fork (leaf 0xe21bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc758730c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1322240c809)) (.fork (leaf 0x17a2844e88d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21a433829) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d452825) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdcdb2362)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc05792f0)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12d82a)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1d439833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe75c738c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23a472869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcf597242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13e25c4781f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x102dfe3fa)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb215c2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15626c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ba36c668cb)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a626c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xcb58f240)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x150870))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xffdf83ee)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c64859)) (.fork (leaf 0x1d61ec3584b) (leaf 0x110619430))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba36c4e89b)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdfdb824c)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021e43b839) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744d895) (leaf 0x14d86a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfadee25c)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39833) (leaf 0x138840))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb355f2bc)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xeadce252)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043c871) (leaf 0x140850))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde19c17827)) (.fork (leaf 0x1822844f89d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x105e04262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e6354698c3)) (.fork (leaf 0xce18c23827) (leaf 0x132834))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227448821) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd5da4246)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1101f7)) (.fork (leaf 0x110197) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xeddd4254)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1b42682d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1da3ac568ab)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12223c46889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12789e)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc6d8623e)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x18620c21803)) (.fork (leaf 0x1422744a88d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfcdf225c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21c434867) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdc5b1360)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b846))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4e01c)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf55e3258)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021c434851) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a25449815) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d83d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xce595242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f88f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x1025fd3f8)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1662ac51883) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x13623c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd95ab248)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xba56d236)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722844c889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf15db256)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1bc3582f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de39c678c7)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe45c124e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213425845) (leaf 0xca58d240)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f73ec)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee35c5b897)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdf5b724c)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d2394718a5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc357f23c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf95eb25a)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61d439833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb255d2b8)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2644b893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe9dcc252)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d638c658ab)) (.fork (leaf 0x2022043f861) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd1d9c336)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e899) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1318b2)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbe15c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x124898)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644b889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12b826)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21bc3382f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe35bf24e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc8589310)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744a88d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a433849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023c4778d1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdd5b3364)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc157b2f4)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6604c)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf75e725a)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61d439863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe7dc838e)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d239454869)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x122894)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c69897)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbe16c2b853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdb5af24a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d639471863)) (.fork (leaf 0x1ea1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xbd5732e4)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be36c678cb)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x121812)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x130830)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646a899)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2d4568a5)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689288))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe05b924c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc4d82302)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13a26c4a88d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb4561234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12a824)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x123896)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x106605262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xee1cc1b833)) (.fork (leaf 0x1422744c821) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd55a3246)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe618c29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xb5d64234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xed5d3254)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c5b8a7)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11518f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e434839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc658523e)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfc5f13e0)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc33863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x87)) (.fork (leaf 0x1b62744d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf4de2258)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728c9)) (.fork (leaf 0x10617b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1025fd260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xba16c2684b)) (.fork (leaf 0x15629c51883) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x13623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd8daa248)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb9d6c236)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x110a1f)) (.fork (leaf 0x1722644a889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf0dda256)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be35c678c7)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe3dc037e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3983b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc9d8c240)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2744681d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61b43582b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3545a895)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x10f18d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdedb624c)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf8dea25a)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61d439863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2644b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe95cb252)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x2022043f879) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd1d9c244)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c1081f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x131832)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba15426845)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x124818)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeedd63aa)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe2dbe37a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc7d8830e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdd5b324a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x5b036)) (.fork (leaf 0x1b62744d81b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d8aa)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac738e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe7dc8250)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239464869)) (.fork (leaf 0x1021fc3d86f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1035ff260)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c698c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x133836))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12589a)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3ac668cb)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61cc3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xcbd9031e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x420740c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1005f93f0)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be36c4f89b)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdfdb836e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43a869) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc4581300)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744d88d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfb5ef25c)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61cc31833) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11a804)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e27c4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xeb5cf252)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f89d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31847) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844e821) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61cc31833) (leaf 0x139842))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1181f7)) (.fork (leaf 0x117197) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xee5d5254)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1da1b42682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1722dc5a8b3)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe25bd24e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc758723e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfcdf23e2)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a433849) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdcdb224a)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5702e)) (.fork (leaf 0x1b62744d88b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf5de4258)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021c434831) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3ac728e3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16a2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe75c7250)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43a83d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xced96242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x105163) (leaf 0x102dfe260)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd9dac248)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbbd702de)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023fc778df)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde1ac2782f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1a233c668cb)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xe45c1380)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ee39c718c7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xcad8e240)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xffdf825e)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ac3184b) (leaf 0x110619268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14227c4e89b)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e2444788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdf5b736c)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea394718c5)) (.fork (leaf 0x106a0b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc357f2fc)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12e8ac)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xea5cd252)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043f841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xd259d338)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227c4e891) (leaf 0x153876))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x105603262)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xee19c2b847)) (.fork (leaf 0x14e29451883) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd7da8248)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d639c728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb8d6a236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22644b889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12b8a6)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe21bc2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba354668c5)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe35bf37c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x120810)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13a2544681d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfedf625e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c4768e9)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12681c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11e80c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x72064)) (.fork (leaf 0x1b627c4d893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf7de825a)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb0d5a2b2)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2744a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x129822)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd0d9a244)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e27c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x103e00260)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1b23542c855)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbdd742e6)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x85)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac678cb)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda13425845) (leaf 0x121892)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1308b0)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394568a5)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43a839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11f80e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11620c05803)) (.fork (leaf 0x17a2744d88d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfbdf025c)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61ec39853) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb4d62234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a8a4)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd45a1246)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f891) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x106e06262)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafc230407780ee1a0a2c9c9ab095602240f94591823e0484232458f935612b404681f28b1b25944aa84928b17122c194c32b0652118224ec49d0d0516264d689a50b020eac230828105d50c6618e831908c116064d283ab0afb01d4070456f934a0eac03d80e08ad30c8418f84608a0f1fdc28342fd85f60bf423245659c4238c227fc4ff1925156627f8c908aaf13fc647455589fe32322a9c4ff191513062608ba68aa313045d2454f89822e8a2a6c4c11741152e2608b9e89c313845cc454989c22e5a2a3c4e1172915162708b928a7b13845c844e389c62dea29ac4e316f114be2718b768a5b138c5ba452b89c62dca294c00b16d5149e2788b148a4b13c4589452389e22c4228fc4f1161d146626a8af289cb1394571451789ca2b82273c4e715a913ce2738ad289932b1427984c9156d14562798ab28a27268c29e4511933e14b2287c84f14ba214a286c08f0a170f1408845099016141e43d884c8a0b16cc3714503864e1182280c4790ac6200c2ad44ff990e000464444fd836e269a27dc111004e045a27cc8ad115e118a27bcaeb15da13ae2b789a889c72dbc2428b7089c32e345c7815582aa269a267cb7d13ea2dfa262cba91756130e0c389a689832e6c24f8b9c855f2d6c5ac8b2f13e22cc2077c0ef1689002e0058b55168a12fc00584ed09e22d541578b05162a2c9c00584f109aa2d541578b57167a2cfc5978b3116462c4c27b8b02897f2c644f78b1a855f2d1457d89e315f9002e27c82af09e22c5c2768b0909d62be42728ae90986130426284cf09c212fc0058e2f1c5a29e2005c00b150d12fe25f8a9489c3138454f44cf899e2ab2262c4c5157913062608acc8987138c56d42af89e213b426a84e509ce2cac5968b1916362c545828b0715f62bd45718ad509f613242618ab5156e2ac455282af154513ee56280fd157d13e627884ed09aa2d045a18b2f166213d45938b15160e13de5798aeb13be2bb227acb31165e2c644f58b1a89e713cc5508469154513ce2618aa489e32c2c2448b0c89db13542758af689ab13b427884d50992130c5638ac915822ad455b8ab1154a0ab455144f189ce2b5a276c4e515c913ae27584e709c62b62275c4e515cd139e567800315a1139656e847915bd138e26084d51595130626284c11575131626784c51555133e27084cf1539138627084e31c5a38ac53b44e380162a12270c4bf1525135626084c91571130626284c11551131626784c51535133e26784d51c5638a453a44d580162a0a267c4bf1521132626084c3154d130626284c11531131626284c91c52389c53944c980162a02262c4bf151d130e2608a97098613147128e2314dd13160058a7c898712fc54544c18982130c7138e2514e1130e0058a7e89832a3425fc9a11511002e4ce8a7a80130024515800a897b0024514800a89770024513800a89730024512800a896f0024510800a800f0024504800a800b00144e68006893f00144e58006891300144e48006800700144e38006800300044e28002890b00044e1800288f300044e0800288d300044df800288cf268c4cf89b888cb26844ce89b688c7267c4d189b488c326744d089b2889f2664005443f931a002a21ec98b001510de4c4800a886b24c40054433925e002a1fbc92d00150f9e446800a87cb1d4400343cf8e9e001a1e6c74d000d0f2e3a58006876b1c7400143b18e36000a1d7c71700150e7e389800a873718f400343918c6e001a1c4c635000d0e1e30a8002870b184c00143558c22000a1a9c595000d0d462c98006865b163400343018b16001a17ac55900050b9e2ab800285cb154c00342e38aa2001a16dc54f000d0b4e2a6800685a3152c00342cf8a92001a166c547000d0b2e2a280068593146400142c78a2e000a158c51500050abe2898002855b144400142ab800e143c00242a9800e143400242a7800e142400242a5800e141c00242a38006141400042a18006140c000429f800614040004295800613fc0004289800613f40004283800613ec0004279801213dc0054277801213d40054275801213cc0054273801213c4005427189ce0022136c4c5001109ae261800884d312fc0044267897a0022132c4bb0011098e25c80088443119c004421f879a002210bc2b1000906b61578004833b0ab40024199855600120b4c2a90009059e153800482cb0a940024163854600120b0c2a10009057e14f800482bb09e4000415b84ee00020acc2750001055e1398000827b09c4000413b84d6002209cc267001104761328008821f05a400240ff82ce0012079c165000903c60b1800481b3058400240a582be0012051c15d000902860ad8004813f0564002409d82ae001204dc13d0001026609d8000812f04e40004095814a0012049c0a3000901b6050800480d7027c0024069813a0012033c09b0009019604c800480c7025c002405f812a001202ec0930009016e036800080b301ac000405780d20002023c0670001010e03280008083018c000403180be0012016c05d000900ae02d800480530164002402780ae0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x268c2c144b7890a04fa1e8c4b707a1207e23c806e81d303a44d2481d81c22692408c0e31349039e07389a485d70bac4d6480f88d200ba0dec1bd134d1ff617489ac85670014159416b893e05aa0dcc1b9134d018600180608c2f121430b41f783ee26aa0fcc1f9135507d60fa89aa84df001c13741fb83f626aa179c2f313590bc617889ac85db0bb44d647fb919626ba3fac8cd135d1fce25e89948fe3250c4d847ef8012266a3f5c93d13611a0e34189a88f67230c4d7452f928a26c2291c941136113be49f89b0891b12344d844e788f2156a25fc00909dd10862108427137502c629780b116c62d6c5ac84bf01622d8c1578b5916b62d942fe8b4516922cd42738b19018e2c6a25fc127134902c63d98523168a12fc3f587b30162139c59b8b1d0a3e181427b851709e61e3428a8aaf13a62ac23f5c7b3134a2cc459a80b109cd12fe5978b35097e139a058cb1901622c6a3f2c25104711ae669c86b91a751f761af85c506d60d9c0ea81d713751f6e43285a90a1d1f66258815309d91f5e06180bf08c11f564d286e90ada16c23e5c9a7028e07140e047c384ba013408847b78012135c277478d8f1a2b0a291c52316991e063c08df48f6b1e046f947b38a462d3a27bc4f715dd18163028afe8f6326b401e803105d91eb64d5808f04ba07ca2b5c9a90ad61ea64d486b10d0d1e9e483890d0c25112e22c844b13750bfe67c82ff19f51e9661886b51865188e4d486af0c461a2a3d0c9a9137a16e435986868f3f34e441b8d3a8be3096c1e485f10225059e4d682eb02ce0bb23cec00508c91e6e636825b18d51e6661f8c41186230cc6128a0718391a7e34f89aa85df0bbc4d640df934a03844f380de8f2f054c20d479592221d623c8c5c50f211e4e43b884c8f230c3c1ce83468f1f031426e8238837f06fc4d34731829e269a2dcc94f129626f22d5c5ab136115c62b685710a63269407489d101c914a625881f28a4b115c0b9843a8a37190c32484628a33264429844f583d2079c23044f18c96193423144ed88ba1cc2271c4690a3513864d4868b14821a1a26ac9a912a6188434144cf8d5e1a8a260c8030ffe118a077c11513c2046a076c36b06ce26ea066c85114c22132005c4cf0f1e130427084e51716138c29285190016135427684f116d62d645b68b1909ea03b458d8b1916b62d645758aed019a16e44d240ed95e62c1c0778b1916b203b457d40ef962a2c0c5898b29167a03bc5a845198a322c8c29482af1671149629482af0a4a2cf45a9800b16d91e3e2628bb4899f2f1c5e2878f099e2eda3c7c4e5170e15242a88535898a2eca272c5350f1e148c5a984e50a4a2cfa3c7cb690a462d345a28b6716b627cc5ac452389ca2cec59c84f509cf132458f44e58992146459244c98a461e3c3c884e509ce1e34264479189ee2bc23c7c60516011e3655f805515811e2e63c800718f51e26659800519691e1e660877919851e166b383c91ac91e0e4d68dc5088e371a3c0c9af1be21ca46f7477f9c2212f470945279c32002470d45258a322ca4293860509da2c1228cc5250efe13dc28c477f8c0a2c0a27bcaeb15da13dc03d89a48efb329c14e8ca483e707cc4d5477b8bd6118c3b4884c8ee726a44a986270d051dc64d384530eca17143b3c149038a06fa3b2c9a7039201242e1460595f6024457e41bb96b22d6c302860308cd06de4d381b7013e06ea3b1c467091211923b0c9b112a619844a1475f8fd226f23aec7c90fa614e43ad84670fc226f23adc7df0ea11d664808a5f11f51d5e2b3868c8eab1a244d447538c4e1a223a8c7e508cd166e2cd85210a350c2e18589ac8e9f36a42128daa8d031a044d4474d861a0c1c232474b810e119239ccc3118661b344d445038646140a0fec1fd1355124624889b082c70d640b1835e8e630a6c209472f82f611040d1472b9132226c231472992c626a22fbc5f708cd1c9e37486ed134a00fc07147238b22119401d80ea8e3b05440f943e38ed61dc4231405580aa269a05bc0b3016e11821f0c3e307c2118217ec2fd05d91c6e0e689a68e2f23144d74715922226ba389cda911ce36aa37cc8f9113a26ba2e4c25502de1722379c41d13f2105a0a5c9ab0296081c0fa46c990ee21fc4de46c5902a16d442646c18c0e18244de46bf813e11922f5c8150bd51ae641d883908cd1ade4fb81bc8d53229c45284628d372f8c5fc467d91022162309c96b0c2519ee4d381c113f2170a338c25502351956320861f8c3e185a25ccdd90972376a327c24f0c1d18fe69c836f1a7518f618984908c77345c69246399ae212dc6b946339bf618ca31bc3d30915124e50d84928c6b1aa44d546158c2a3812319c6151c0518b647088df1379186e4d3840907fe06f22ccc5990ab518566ff84bb1c01180640886008c2725cc4de46118c8e2402307c1df045918064078462838307044d345ff8b3e220442845fb86a60e2423345f98832283c20d45f3901621ec42b45eb9026118a263c4bb098d17a612a82368bc3123c4d842bb85760ad423045df934e054c22984fc8b2b0b142ca45dd82a6104a2ebc9b10cda173e4aa893e8b9308dc50282308b8b0db41b484648b8706ec4d345c1801224ac4b7899a8b7f1f3452a87d08b7b250c4d845bb915222ac23145b18bba26922d5c4ab09151696431885b137916862f089a48b2b) (ReplayFast.packedGroup 6 0x240a4aec9ad088200fc17541f783ee27dc0fc494f816a02e446f424b849606fa4a5c4a909661faa4a2c62f0d4d10d649487ee87cf0f9c21a89bc9287077c0ea482d853a20b41ac443587ee10d447e4941838a19e249fc437137924f60b388db03451cde3908737104524c61de80af073122c6322864108c50f7e45883df136124be0a784b6925b054c25887d90fa21f3414e845f08250f3e3fd83cf0e2d24ae31286849127224c44a846292431b9c48fc6470dc5243e449890e83ab02ec46b41cf839e07542e2491d91c6239423343d987b20f4c4d7891b92a613ba48bc473122d246627589a483fb26ac0fd89e503f91ade4d386b70b85245e39484ee9227191c4888904921f1c942af424b8496097c4dd4909850209ea480c29904f5026604c8097091523de37181df0e0a26aa47ac9b1095a122c479c1e503c61182473c1c503921712470c14d096d237e1ee83db08c1067e0cf89fb0341236e0e281c908c9236606283bd0731235e127823d02de08e2394c729135d1e56323879491ab26c44a8889709dd228601a8189101d16b62d684e6913f227c450846291a71d0441148d1875a26b2467c63f1a8503a64d280e913ba2042466c07901c9232e6c58d9e9193362c6cd45559b0235742aa48899a7a353242ecd1b1a5d210668d8d2a907b33f4688479b99aa33a23c5ccd519dd1e1e3c587868f1b30dc6254789986e31423c1c54b18411e066058c208eff302c613453d8a7a2fe2027c04f17a91df65dd8bd48ec7013c5e7455397762f3a2a2c5170f3633fa28bc5170f1233aa28bc7630a2e15142a98c9c8ec71df466b45178ebe145c4208c628ebf1d7441e8c4c8ebb1c443c68c388e23152c3c18c228a97152c3bf8c0c8a9714f43af8bfa8a7b13142a58be4898b013c29e8bd0809f14ac2628bbc805f003c0068469009e0aec017406f88f202cc03a81dd00dd19e618687e30fda0c1c3b14655890a228433c86548b0f1c442c345439112150a3adc993130916164c985848a83264c2a0460d93221832264c4c910b913de2648b4909ee1d745b0452b899214ac3ad8b4a897312e43c0484390861e02423c4b9108d231e4218846918b369c6db48c39b4a36da45ecda71b6922ee6d28db49173361c6cb48b79b0e365245acd550ab122ce69b8d48915734d46a448a99a6e351a44ecd351a8d223668b8d26911733d4684488799ee3422442ccf51a1521f667b8d0a90f3153c67044ff98ae13fa43acc5909fd21ce6178c4290df30b4621486b985e3112434cc01182d219e6018c188017002c5f8486180162fba42ecb490a55132642e84c91641217658e8b368a4f382429345519c0e149a2a4ce091c1914d67038e0c816302c45ec451581622f5a005c0b100162f6a272c515177d02c642e85350aa2152405884e51711217628a8bc2909314545e045279c16149a30acdfd0c291e066f68780908f37ac3c047b59bd21ed2422cde70f6912e66e184b89087370425c471f9b7e1c7a3c2cdbd0e3d18166dd86048ab3358c2ac45579ac2155a31ccd5f0c721e146b546398c7235da3cdcce70f131df4669454f9946153a2a6cca10a99151e64f85468f0f326c2a2477d8aa61e1c3c48c990efa32a23c4c789196d1e1e3c38cc489ff31a427f452d98ce14b228fcc650a3d1e2e63085168aa721042a9878b18be1e6c637478b8f1631f2420cc49107b30d43c6cc1f0f0730243bfcbf70ebf2f842a5cbcd0a7b13145dc452b96be13da262c75d098a152c29e8b8116ba14aa262c4c517591d765a3875b963a2cca279cab109e5159655784f28a4f1594293877f1c2d149e2938e1e8acb15943ad877f1c291d6e2938e1c897312e46eb87831b9912e625c8de08e3f1c7c6ea87831b951c7e25c8dde8c0b18146e987831b91181625c8ddc8ab315643c28d6e8ab318e46bd45578aae1e146b645578c7235e22aac5550f0a35a22aac6391ae9153e2a785550efa32c22aac789197d153e3c38ccc8a9b15342a7877d195d153e3c48cbc8a9b1e1c66545478a8e15343be8cac8a9b1e2465d45478f0e33222a2c5450a8e1df465545478f1232e22a2c787198d13fe27f85450f3631da2a2c78b190914b62ac852d0f3631d2296c78b1905147e2ab851f0f3631ca28fc78b1901145e2aa85170f3631c228bc78b18fd145628a854f01622e142a34515898a2ec227bc4f70a9a15142968b8289ef13145d744f38a3e181427b851709e614543c646298c5226a2174c8a10c4219b430b40e38d5a1ac435986af0eba1cfc23385390f9a1d6c3af40e1935a269401f80e301c20ba44ed874c8b1726c4254858a8abf00043b487430e3d156e23c855f0ab520ee23c80a9011201ba2cdc4690b35187e242861e907311e4046806e906f11e403a831500dd04fe242817f029e04fa004c0091335166623c8598906b25d44bc897b0bba26aa386c25b0e1920ce4d88953113e24fa418c35f141e0d82345c5b50cce1402344c36313c20d7224ac9a90d1628cc344448f93621254502848e814f1224053448b891626c2417c49513611a9e35389aa8d471a8c4d546878d0e26a2342c685135120ae34589a88d4b1a944d546a18d4226aa38cc0070e31208e000871e9043231c4d744e98976263a25ec4bd09d1039607289a48bb317644d245db8bb626922cbc4890b2d170643f85c084f7000413d45838122))) (q (ReplayFast.packedGroup 6 0x2bee11a89e9045902de23080b7101d2be629084e28d7b0f2444084fa8d771aec35e846695ef10ac4dd4af590022bce432884e8e3b26ac258871c95e302f45774a0b98621b1c61942ef847a068a176c9ad05de282c1764aef8116207a054c0a9015611823d8c1670f621192576cd511b42155c575ca991b212ba614d868895cf282c1a14ae588a6104a571c45308352b862db85b508c5279e08889e7022524be0c0892e95bf1b9c34147b3935e18a43d94add92f2251a56dc29d0d111d163b488230e821d143444a0d86be28341ae4287850e26b20a1c143104127761a389dd06812b660a681f293eb27d44d74a3f947e26ba56bc08f06bd2466374856d0bb101ee03d891895ab11045664ad391da000c2324ad18cd225544a34ac19582269a51fc821147e1fd2567c67312ee251a566c03f03410bf64d682b905f92b2e0a78412959325543414ac792a6251a562c9a7037a275c0df4ac3935a0eac4ae40e7934a00ec1d580e695732ae44d44ac180922afe12e84fc957b22444ba8946957726a40a1868312a626ba376c6e70dda068a55cc6690ee5045608a805f02212ade31489ae956b16dc2f54aaf955e13ec0b18464956733946818cd10f35198e25584b50fe1078633181e113552ac64bb87ea955f047c0428116955b207403388109557023c1ac45f78bea17da554c953135d2a9e0d080a503452a96091812513752a8e188829912112a8610b846494ab1db452a4837811a20da52bca3b0a5528564d687fd142a0bc252ac8810b6621321c1c8d107920e0c42b4991934e05240e281bc893f127c233498f850e26b22b2c9af0aca368c4628a75131d13964c88bcb134e2edc4f584e517a62f9a45ac565131d210e2b288429093295445a455594ae29542aa46058aca181231cca550c711e1e4c888488ebb26743c34547933a151a279c99109e61d74628454d933a153243cc99d10f114564c88514953f2644272404f89e6264402740b1932202c228bc991133a13cc28b4783932213cc3c14711932213cc388454589e626444ce85451a211d8e27989910ec51d7e4c884f30ebd2a7627989910eba312a29ec99109e614f2262c99109e61312295c99109e614aa157c99109e60aba2a5c99109e6152c6134869801621a2433c00b10cd231e2b288c68973159425c48478aca211a38fc5650e3d1e162b287849173295c45c48b794ae22da2abca550aad156652a8d570ab12a6e52b8d829533295c6c24a9782a212da2d7c5af102a213254ac4610a062a4e14c8358952305fc0c18460951f054c0fd4a8d8f32301460746cb920e24344de46c78d961b1c2334a8b9352196c544c6b109c12a1e11e817b0341273e07389cf01c9201e402880708c52a16229814f09f92a0e0578116950333e433c8cfa94ff0af4161846094fb26c433989790fd5252e4a584b114f719cc4d545fd96b617f45ac49f79a3218fc4fb4a79935612c40a981f494ef0614127823494eb36c46d987131b323672539cda911da36aa538c4f313222f2c29e4a6f90ca169c4274a6b90f62162530c9a7049e297e0a981be94bb198433489ab03c2093c11b4a5b8c2a21143198a5294b313c447c46638cc626a2430c6e71351002e4c88861001627ac5e4400b8a2a002a52bcd7d07be35fa4c8cb7d135e18a45bf45659322269a279c9ad0aca0114279499d933a26b252acd5b1ab20eb2529ce0f0a4d15ee2d7857b09cd271e0568255138d11460bd8451087523b647688eb08cd117e22f845311f929460c2818711f5293e1d98398931b02b44c64a4392ee228c4a34a4188be114c4814a3d85260da43444a3b96b6049c5ac4a3787420e62519c29b07720d8a4c2c985135528c644b8946945b00cc40744eb89d615b41a24a2b944e28c44954a2988a610ea2ccc57b0b3100264b98008925726a4357892a944f26a435786250ea928963a488dc94431bf40b7823087131a0c1c48686852f0a5c13d4a1d850226b21d6c3ad1359286e01b880e934302044d04a0984aa269a501c41308360a4c07f8464940312ac24b499b849e266a1a6c34d06961bca186c30d0ff907665ee81d917bd1aee61886bb186527f65e5855293ef347427bcd2d1a7d13264d48685147a1a1a157c4c9055e13da4fac953135127ce03c88da93e3336467649ef9b5223b46d549eb97ba07345ef43779a720ddc69d49e3811e04424efc4b30952148a4edcc07181d1af661886bd18650026494800893a70a6420949d188be269a4e6c1db03ba11824e5c249046127263e68a530f9d271e11e816f046126ce35689b2928b26ac3578944938b158c23149c380f615b440e49c185321bca1c8c3910ea926fe12b89b988b612fa4dbc44d137526d612a811093671acc4de49a39a62350a4d0c071103d267664a8287192d266e0c2822c8c1f09443074999921624544de49978a3623ea4cacda11b61264e3a489270fa50dfe1bf84649323373c22f8dd0931f231c3c28615108a14d43198550931b08f42e4498b8d62119a2cbc6b10b2d26262b184e6930b1ac42bc86a492f715842734233845a27f41194971935612c40a987ac92db0314128811086a31a0c1a88754925b16fc4964969891612b44d540b5816a02e423049658dce22c4371475190be21b431646cd8d9a1b1c36589648d9b1b0c36586cd0d8e1d444de49658fd2119a4b1c923120e) (q (ReplayFast.packedGroup 6 0x2bf2420c79b0f1b1e343ae406f811a0c540374555908215521b0c36113ca0d8a5d1cc31040e30ca5d0c0bb02de08f452e4b9f84a203141194b9d934a01e41d589ce973709440bd823d015a136c11c4b9980e62bc2262cb19168a28ec262482388c6139c4114b1b895a1eb2295cb190a561d9a58ccb19018e2c6a5abcc11184a2d5a31ec4ad0c792d4e0478b52972f1bf46784acb88c2261e04683588bfb199433384628a5714ac15785fd1689161e46f829b159510f646f813e865b0cb434b843d0b06260c2c3898696db26940908b6c955712c45554b9586da02144184b93956e1a025c8ccf90e9a33ea5c7c51f1876313a5c6ccf9093e33ea5c5c31108c12e260798464970f0c4c54c4b858c72363250cc35914320d6a5c1c06d08c92df65be87ea970327dc31c4a998b8a28f41af808508c915f6432857c85ff1e2c17f47a98f522a625bfc33f00d60d1a2bec56d1031147e2be851e8ebb15f43ae452d8afa14b243ac57d10e913fe2be84fe8a2f15f428b45458afa15125beca490a5d2c0e2cf8b028f9b11942e2828506890c1e18387cc8e3b1c740ed89aa96f712c4043835c8d8f111c4d6428b85161b1c35781fc8517119c36386b103f909ee188828b04f52de6468876d0bfe0eac4d24b7791462dd6493890296e70d7c1ae83c9053a1f4a5b8c09f013a069a407c24f0459030e061804d101d27ce1a38343050a27ca5b7c4990936256225ec49b09792db64d2803901d12b764058adc96d70d8c032835896d312a425987f096cf0e7418783988b9f26c440085ce950f00fc5434b658b3a1ba43714b6391362c924edcc3f0f321e944ed4b6191361e525afc9b10ce625cc2914a7792a626a24f4c42d085e11924cdca7713d2266a5aeccf90fda33ea5abcc3d180a1e02569cd891b1907e621781f8883b001423341f9885a2b4a050c9ab04a207e405081f28147028c20e4b55848a1a0a5a9c25103e52b960a98ae48cdb19b4337846296a328c44d74b4f8b6a13c2521c66114852d363b6850696970c5c3f54b49934e093c0c285de968f023c1de835883af26c444b81d68afb31741228c5a816302c45e58bd28a03343c18b8d0c870f168c28042e785ce0e1c23140b5934a118405a857c851b0a3413d4b43895617725a0c9a5075600fc06f49598396071c4dd4417937a1acc4ac868682a3004c00788df0956054420b4a459206291447c44fb877a13ea579cbb70efa2f9c5f489eb1792154a4bec4c115e51fbe4be87ee967f25dc330895314612a661c48466923f1c142ce891e93db13c4382899d8b3a1b8a3cfcd3f1a821e7c69488409283138c4a0459b852a166a4cbcdad0e3d075e40088b683a307440eb85c48b37146c2cd42ff9a020bfc5594941808a26b2117c22f13da08d245bc951116d21ce488899690d721cc4358c31186630a460e8a07183524fe3bb88fa917326a44a98350916f26c42778a4d0a5d10ce4d889af0cda18844a985bd0e2e2084219893e8c53189c314862512820692125c9a706d60d9c473824a9093212445c45598ab222e22a3c559116d147e28f85468a2b14545f540b181622fb245cca991171153e54c8d928a9b15344ce854f19c51cee2a68cde8dfb153466e45579aa6155a065c0c9019509164d486fd048a2692390c73b0e412c1e1508b06931f0a8c45683e3131e208a59ec80115a1186630c89a8967726c43348832950b06045424a2b945626a2510c6e9144125a637486fd02f208c2416c4b31059250e26e89428cd719a44d8866b0cb625a2450c2c511411e5e2558796945b013451642b587b60ad257bc2bf07aa2a8a24fc7e30e9a1fb424f499f9b5236ac3a78af6925f0f5c497483983ba032419388388c3b05840d684148ae7199430e86410c2d157633385730aba16b2487c7ff121d130e0f084c30dba08b2399c287133e1cca3bec7870ef9233646689a496731c9440c4b378eee1dd42314b3592ea14ba599c9550a452cb64bc852296570f541eb8460965319a42774b278dee1dca457cd510aad175e4d888af0bad0146028880e8197032c2304b258c42185a591c9b109ba12424afc95f0fe5186630c86af10552c860ef8a00963f198456e4b1d89ba2bfa340c9a90d021a0a51cca39135d2c5e0268670877f0efc1cc4b158192207a589c0bd018211824ebc11713ae0462588c849116d2c3e6688cd8945b02ac0b88a2c86170c2418589ba961b131429e869b13d62f22585c88f124e244a54dcd3f0c732a6c6a7863883ef07dc4d54a7596b604b45ac4a53935e36246c68da3118a231c30a8a530c66211453a878496131db4440884c92b7256c3f948938eda2bfa185ccf9061633ea390c8930e42208a583c72b142f1c94411430999f633e418489ac911333e450b8cfa8aab22242aa4b058eea13c2354c5b70b6a1aa2453c64b114e23e2581c88110ca2162580c1a913aa069a301c1270c06269252bc4e708c61dd4426431f8b46158432f831e948f05dc0bc8460939f273c4d24a398c4e244438b4681948e1a020cec19d08c9283e4d58c1b0f4a309461d441988a610645078ae28ecf26945988a568be71d9c4d345098a1228e42f94aff90ae28e4426457f8826059420d44e790122034231431f901a15fc27342b5863e0a5e14082b5052d03e607c80e895fb00d417541238246049421085908f3331043cc8c1b1849) (ReplayFast.packedGroup 6 0x26ba0dac6cd02ee06d20cec19d06c506d64d48855135e26c42eb84b113a22ef444b866f166e032c0da886515ea29bc42b82e707922c1c0478c5c90ab075c4d747b594fe286a3a5c2930d111b360bb89ab03ae26ba2c6c29308c908d629589c7165d05de11a8325135a163436681e703d205dc53f890109ea2f0c4d346cd846a1374062823304aa269a2c6c9ad046a0c9425483fd07b60f7461c8503148e29fc5e189a6846b1b340ef84a91352269c0b7824f0eda08d43b681df095225c44c689a513aa26ba11ac80f15f608d406389a5048a15b443288550792023c4b880bd01822a4c46f8a970b1a2e4a097cb5b025e2d62366c6cd131a269a19cc4a91b121d2c6d483f106711b364d5876d0952269436689ae8c6712e430286150f6a152431985268d9b26a44b088650ada1b3457f49d593522584432856d163a1b36537884f079219744ea86cc90330f1462646cd90ca15b44b0872510320c4c3664c6d876626ea064c4dd064a12a424581e703d2032453f8a1b17c1310e14f8c4286730c4c5a083390d112f160608bc490b7216c43b88568c13095411c4607824207240304417935215b43038609082e26a25ebc2450d0d2e863d28c1c92db01d457746cd943e0d8a2c1c1a9156e1c5a297cc310d9a30ca25ac20717ad06d64aa89ab134e06d40ef84dd173d06d6277852f03c22e8425a89a516060ef40478b53036a25b2180c3010b0531ae047825d13cd26d637089a7019a06d41e489b498d3010c40e4c678eda032a120c1c7048131962a78da098c708f45d386d117262b32630c0550a25317e11d82388fcf33e43f38cfa8cbb031c2d185a716a918c632e863095a733e467d8b5d15a50bfe66882ff1359317614e8a1898b7269c5e589eb0e213126295898d165d2ace5db89a7179627ac624488997aa22245594c5999da312a61cc3bd1871315e18780ed1061313e18780ed06c508de12482368a070ef462b417782f205dc2818c4f148d314e629852c93d336a44f48daa916f235445b81e112e2269a62bc4a907fa313446f4c518a9e294a5f8c9ad007e2fc2549c4a908c20ca4549419d96d600c40ce4be797ce2f3a065c8fd14ce23e2064c0c90196313e53f89009597140c56548b79362225c45b4c4d865630e24c3c32b130d312e6808bd48aeb00fc177450d84ba14322adc5750ab531262a9869a988b0f241c688569887168c4be4c4185f60aca61cc08b06b130de0a687ac986b1f5c5774c2f8d363042616c69b0f01309e18785c5051d308e30288418f6a18ca280c8410a01308666d8cec982f34045ea8d1c8e9734a46918c16851f0d8c1af828f0e95307e627851e98331a6c6088c2495430d8c5b58aa0982f34c445988cf162222bc45d8aeb1b4236c4606c78514b519b64d8866d0b9d302e04787c29813020440f42f385e626b24eac29d160d0bce17989d505e1301e3af875c817f02fc0458110980722ec5758995932a20f2600c453134d23b66d488ed1b552ffe5708b4c97fb23445fa4bfb8ad6119a489c89712252fe668f8d2d0c7e34fa120c241034518c63188b249143013405588a0961b1a1c3428245161915062a0853294872554521402f806a00ba5fbc08f13cd2fd643d876d10ad2fce3cd85008cbf197432f846297e326b41d182ea965326c44aa8b2897df30c41058c3286e704ac1b980a697db2d4c4d54beb864a0e8c498491f8ce6247a4c4c09113112f96313868096ab26a423189a70cba18845aa85c897c716a43074be1936212a44808bdb89ea122a5ecc8650bb1234e39288d2932f22ec575899697af082c2324a6b8fee29aa58cc6c910b1265e6d08d8d1b6236744cb8a5a96071db45814b0d956e069a57ec7cf145e1f4a2ccc65f0b312b4e3f18466939708ec1238230908b1fdc43d88548fc308ec4e546af8d621abc4d987e108cd1e6642286328ecf2c643b345658f32153c569856494e32bf458c8b0c94a71e6452948b595fa2c64538483d8f3222d2280c501107913ce58c8afd09e52236280888c8c77140431d404f9632013a3c1cb1915fa1e0a388cb1915fa1c423b1cb190ec51d7e58c8afd0ebd2a7658c8afd153914f658c8afd0a790abe58c82ae8d372bf434d454b95fa2c642a5486995fa21a2005cafd0016300460c46158f321852319c7990c652f562808d1297a32bf45ff4bcf95fa2ff25e6c5011a292f261f18b0694d71db4535498b8d5e262a5e3c8650b52213a5e2c037005d2f0e01b80c294d721942d48a6a8a8b16a4371451795fa140458c8517107a219c2a24a5b8f32211c52d4bc1939a0752476c9e9091223b23d9cab71042299c3d94bbf9222191c47d4acd935a1b1c4888acc977b26c440088d495cb12c45724bbb93a2114c47c4bb9910212be3b688508947128c2578958976b1e045d9c7890a3d2ec64d889531651284650887fc975f0c5c40083449697148c5348b4a975b0a641ae4bab821e11925d4c7050787196c4904027804e00ac33d402d812600b40ce40ff878612fa078c0ff01e206a20a2c145028212da599c9b110022cca53dc4a9096229ec4d84867911233923cccdf7096637e21cdcafd17fe219a0e8cc2b0f31073e0e781d101d90e461cd839084171ad410589aa974f05d44d34ba58d0617ec3434afd97e607845fa4a8d935630746148a8c8edf2bac6d047698ed21dbc23149e58756)))) (q (q (ReplayFast.packedGroup 6 0x3325b9c25d0bbd13a627489bc830306240c04b6b82aa13f25abc14703fd2d2e4d5825d16a5292e4f58be68d47014c12e8b4a8d431a843518a4b135523763b68b0a894f129c4dd466f9a3e36245fc8d2d0c72351445785470cdd18b631688dc81ff129c07f4b53935612ac0a981f2951f26ac2558a8e8a4b110429249fd8efa27f43eb45878952161a5a5c3c517ed06c66948bf9119e18e42ab81b083030604230439987720e623bfcc05181e1dfc4d44b298b662ee258dc52314da13ba557c0af04ba023c1de8aae910b2acc5ab46bb99ca222c4428cf919f62d7467887e30dfa1aec586cc3b0a5905de3638177120525fe37e897e8a8315046304b078da223e257ec6e111f1200e3ff880315f713c46334811807e0e8c4084af3808608e2262c9a516621312577cd0510e12b5e3c687a51351130e06282550985283e26d880113611f7e0f480bd04651abe3ef86ae8a93303c50745278a92149a565c6e90a8904660428118953b13d43044a9583c219a42454a6f864a29ba542cbb3174213ca538c6e909c129be1de89d48cfb16cc33e4a358a7216fa519cd3f0aad1826056860894471cec678483b83ca20ea50fc32915dd281e51a863493e7254447b49e596b61b045ac49d5895a2b5a4dac9ab095a078c61b477f8efe06d2495ca271256091403d80de8aa32a9c23245358a6a15424caca0f183d264e20583ff09151236511848c877f0adc1df498f82f20ad427a475d91321d72304c23d02de18224c3c2af0aa525fe678895f9a0a1fe248fc089103d246601f83a310391e3e27a878e9083196c5b24605989600b45ae879b14161e3225ccd8f1b3a36cc3c284b90a92149c42086051b5e23266c488c8922f0c4c076835e9203163434448f791222b3a46acd331a85234e04789d68c6736b431948b9935614cc230859383ca164a21ac97f0869164e4d5825d0b2507e66d481f91b5522de4bc8a30912b0ad42c084609127153c529488d875627ca2c3c013001e161a21ec1e7002610f243ac6ef123d1c861418c4285430a5415087208a9b21d42a644ff89fe153243cc87510f1185627f88788a9318542a445358c2a14d2438cbcd111921565e68d228ff32f3469045158a2a2f42058c0b117a114b662a852c8faf2fa45e7439b873626aa3d9c4c916191e265068b728ecf078447b475f90022c0a3aec7f911a51cb60638be28e4f2c6c4d546fb93ca26b2376c1df17351b365a589b08c7b18f44d8459b8506166a34dc295160d1a06150898e8c630f7c48b451f8df6147a2ccc8950c6102ae2b08598805f02ac017427f8f6626ba13dc27f04f50b9e54289a685930b24173466f95d6294a0bcc17917890b4e169875c8cd72a945414533858614ca2c2c1e303ca29fa186c03d061915f60b8816d08c1157654e875c8a6705c45e1451f90e2257a289cdb11bca3032287c76d11f107ee0f9806303f513de61d8bb2836b06d45ab44f389e6147a272c91913490f9643d89928797168c2d38462872f0b1c231438d90f6224a17fc8bb13290bc634d877e85a7301454e41b195d636346d08d9d1b6236b43c2863282ef223c4d7415189ee155a0a1cb6d0b8903262728bce81732bcc5e7402d9a062f52015c177135200b401589ae805b26c45948897135d00ae4e88c6705fe06c40bb89a7019227e45d382d3135a0f2c19289d10eda02e4015838d07162fc4363890307be225c48088f5009a286a015c76d0172269c1cd8b030c9a2e9c4d6803f07460c9425489a90056225c39584790d161574048835902c60a7457e823d155a127c46d82f103520e4c04c8a7e80571db405c89a70c9a2e9c4d6803f074626a44b083250952240c3638bf10ffa0e4c16182bd0286091439386ed154e00ac3748245072a0e2c3938aad005a11940b0836082870e5c3928b07121e0a745b589871596237c0f188e10132050c0a8866b156e22e40fc4397934e13c423c868b049e29fc04881e303e502e6192894f072e02e41ca8bf112021b1c47a8897120506c64d580c985a626b40bb89d118ce269c5d3876d007e0bfc1d189a912c202b411e86d113861a046318ab7120606a41ef8897036203221e5c45d134d0b4e17f82d302ed0e6e2548325168e0a641de808f1636078c0f287d70f862a52180c64d179213c2169c9a9134a1ba42b68325095226b44e885a910ca16c42ec804505a60c0416989ad008a26a4374856d12c20c94254865b0f521cb42be8a1f07ca0f2c5198b030eda319c3e7864d00aa144c2a08510860326ac581876d18ce19345a38511053a14cc583858509e20c04345433991b619ea17fc2ff02ee26b43ed89a5047a00fc4d78a5504a2023c3ed89a50eda02b425889a913a2319c45b86e10da21b744da81df0a1e2d4c0ff88d1140e270c27042ff935e26a40bb89ab0fb6269411e80ad176e2a7c058839b17a23014609886b183630a43d28c3f10ea1d9c5798bcf181e283c62a852d0a9a2cc432d89d112c226b466886fd0cde339452a8c6719e22d14368887d147629c44d38bcb144e15ac3c089eb15a61e243af8d050a3e1d745e68cd905fe22345ea83388cdf11744d3433993521f6c4d2803f0eda196c6a589d11b7225846338bbd0dc2143c46889c318c6240c44b888f1bca366419c45d783ba2a520dacba1187505de0da89a902ee269c0b789a5047a26c40568a5d11aa) (q (ReplayFast.packedGroup 6 0x13ca33ac67313d914f633a868e836b14f40da4a9790022fa2532c53d194122de40588b690c3218455c47fb8ff626ba50bc80b062e31ea503c97517e126865b989a68b7316e44d34919990a269a408c8111349149615c852482ef11040bb48f592322692420c705108120ee1ee81e3152d124e4d88493091520e64d887f114ca13ba190c32110751a9e03c8c7281670cac0f480b3134115ee40a857a887b26ac50386a6801f003c21e437786ee34e2407cc6d189d13ee59a89b0871f269c0b78a60842f1934278864b0982285a0dec1bd07260e3c66989b1095a124439489ad05860af447a89a7072a26a446f808d103e20dc03d89a5042e1ba441c865b049e14a210bc16f101d06f625889ad042e0b0c66989a707260e3c1ca84fb135e06f44d489530cd2023440f807b10721ba441b89a4837b29fc04789a912a619a40a98add0dd2093c41c852903fe15844f686b510262cec0de875495bb07544d248399352054c41c497b902a25ea41cc24f0d0e14a435a81fe89f705bc407421799a60e4c5cf8395071626b415e82c319a6331c1c78779135e12c444b89a709f620e44d3808f11a627444938153192e01b410b816f193120e628789030c9619345d386c70bd6269c04788d309f6325c036883900460a4c6374839934e097404785290ce6119446d8c99040e26a44a98bb10f662b74281807b028a20e423042178526105410b8364882703740d0415d82b205742094cd399a60b0c4d64cd3939a0af44d64ccd87be0784394847103b131be27d808f0b8a31ba2eec9d1124e12c42ee4ccb840203b2664c621093913ee12e84fa998f0b044d64cc58b8a0d82038c9a5023e01c44e744fb811e13ea5c4c89717612c6e0df8cbf17112b664d5824f15b11bfe58d89b0872f1bfc3f9437f870a0e5a034c06900ba07d21bbcd3b06ee0dfa661c66912a61fc2647c9a5007e323a5e7c9a912a628aa347c9a912a60ba4310868f0ea9233602585c28ecb269c12a876484df047c466424d88820bb2094c24d025209ba04ac6b7037e012c5e74065812a01940ff4a45924e223c5224cc19146327265fc1bf005213f265ec5b311020332354c9270d52143a65dc9fb037132e61b68342996f00fc4d64cb580ea2bc2596c4410ae929f644b8bbe94d326c44058b2d14d229f2593c34500f62c9c4d44c3792a230da41dc07510752ae603d8ab880770eac01d87cc8ff7189c4a987fa996720341c64cb19a6622cc58888bb118e149c3cc8785195f36c46d08aeb115e32b631f8d4299570c441408344993b249c3b68a4486b3005c0088329095a0d624a5c3c9077a2142050c0a108c9028e0518412906b16a44a58cab08a60f4c0b985b70bd616d444f89a5018e26b41d589a90cd2320c6568979106a32744d5816504ba32340df4cad934a0eac1898a3d191a2b12655c9531351252e2db85eb0b6a227c4a54ca992a626a233bc5b50b6e227c4a5457b8cee15ea653c29d0e920d72652c9b10cc225dc2de4117824a0edc08b4ca38bbe06fc0148a0284fb09f41464ca1836a307a564c9a90dce2b2264fc07b10c21a0a073c9a505020a1405484650b22039a563c669158d0f461db83d095932b244d447738ee626a264ecadd12ea2b8c4d546bf8152118402680ee806300c435f4c9b934e05cc2298a3d0eca32664d388db08ca05245624c9782a609740ff4c8f934a2a9c6474c9580aa1f22649ca550c9619342f54c9196e21712647c59101d130ae0348c2a991b26940e288db0b22322e03c89ce80d70db403583429913239c4464c85838a3212643c5eb167d32160a381be9907254c44f89468233047c08c47738cd21b9c3b94c818116207a621c1c50392236c1498c4292db02a4516896d08c131fe55b8627034d2af64a9880b1579170638385c087230d441c8846698fb051454c4c77936212a446f848e86bf26941d58aac80d701ac02e835e8127024c02f835e80a3118415d8a9100a12f364d3816f17992b9e5738340985702545738c7694971e1c4d38bcb17a6292a4edcc0f151a30ac4ed4c7b803e006404285c506bd2f964d486f717c916c64d2856d10ca16c263cc87b0eda1d243e44c77812a01a41a04c7586220a643444c7386da021408f80a698e3136c2914c6f89620d92631c591139d047602a811c98ab26944d6803f155a24f2626c0851062024c0894c4395421bca0dac52b0f0e2f4c5f38c110a9606d44d44c3b85320f545724aab85322aaa61ccdb114b71e1452d4c37936220042774c0d934e06fc2bf88da97ef244447d49c58c422712442c8850a592a163888a848abb30742ae4763968a28ec3b141d9936217ac27741d397ba2f7c4d381d903a51eb64d581470f592ac64d8867315612fc64bb84b31356023c0b14be9862e0da44ee4be38b8a27725eac51b1209256e1af83c90f9116e60e4804b0d6d13a62dc84e89193218c4ad44518882114238fc71f119236ba294c9ab02a614a23c7c2550f1d047608e84fc96d7096c5b54bd18b662ea24f9c80113e512fe31d889c84c3098425f4bcf828e11925e6c959037d2f260b988db03852f1655b88e0837b2adc21e411d823a06f24cec9b10cd2173a377c6ef13392cb64d8867316592b8e0a98ae29787061426f843a83a7074c2324b9b83322e6a5d0c9af0857244444b8716884b10ac21289ba9737057c20a4b9395c2) (ReplayFast.packedGroup 6 0x32fc5478b5300c61a720d3c03d0392068a079c0d901e6069a3fac15300aa2f842ef80ca89f713ec4d8427f84fe28fc3fa86c7033d321664289a6808f031405689a5071a08ac023880b044626c4254849285a30b443e94cb98c8e1512657c6e9194132a618f84f11595328e4d38c8980a6269c0a78c8588ba13f2508ca110fe5320e4d884ab0925318e4d486690ea90dee69c837b1a7525362788bb28fe71b1c65b82ea8de32434378886d129a1fca023c047135125264a486ca808f011c4d34be180aa274427e4047808e2f8433284e7015a03141c689a4808f086c1118be10cb619a44d88469008d298e4288a63109d309e313865897c326bc19d83dd07b62c4a5e1c4e7071916663258598976b0a14179433b867626c2023c8df008e2d4a5d9c9270a1d2c7e42089aa87730ee46134b1b8eda31b2377c6470ddd23363b688cc941701ec57349fd8b8a2b9a466cc9318d922d6364885f10a102560e780948f03269c0e488cc83a722d460287810a5627f43bf89a9176613cc5f78a0b000a074a381c7030a092a963b68cbc91270a1c3fa44298eee138a211c8af0c72156444941238246108c2148aa494ef2da454c4a0780f232e201cc46511b600e417741b99912068a0c5c1b9031613f2393c9ab029a1c9a4ecc953135d273e4d28245007e20724d0cced0c0b312c3028cfa80072fbc001496d9b4222f461c43f78f920fdc3e84181934e054c2298c3b010e06046514189934e062402689a0926b02bc063884c8bbb269c14c85dc8c6f12a431b417d82fa0b1450d466d936222445d840038f4a282c4d58003174611922d7c9a7037e27640e040ff89a603fa225c7750eee19b213cc8fb0b5e13e213bc27904ee112c07f454983be26a46028548906b118c3a088228b57078433485aa8677225c19d46df934a047c5ce46d982de15d235cc6b900060dda138c9a912aa15b43434139827209a413889ba8d3f0a4c1b4835c8d3b2c6c0a484648d2b028c4d346639356306c3d28bb488ab12a41898a3c874f0c4c277433b92a620e203ec07300fa207a17ac923125226ca13dc04901dd052e1608bc2824b26c427a848c814726bc0518124828726a44a986210d3a0ba2051c2f5029626ac36f86d30dc216dc051889f156a09ec0518ab5101616a44d283a704aa0c5c36f86d3126a26a43108c9b02861d5213dc9a912a6188417487610d2a1d520a1c20b0d4d028e06385a9134a08f45b680a30c1216cc1d38255062e052c22a84530dbe1b640bd89b107a6079c0f489a904f60cec0aa81490286198c51e882710521a7a331c4650b221a9c10586bf087a31d219dc4530afe0cea1d3c4a9136212cc17a814b135616dc44f87611351028e17a84550dbe031c370821509b6087411289b10b6616dc2d4880b156a0c5c44f89a5196a028c53b8b68814712144d28453147a028c242833b02aa0ba44d440a392da0f5414c8c750146050a19dc45302ba118435f804d023e2f22092c9af024a136c4d885b50b6e227c5d889a8824b26bc22986df0da6031c0bd866313620f4c2d985a9134a095430489a903ce07a418984a9105e09ec19d8125074e1afc4e7800100f63324570433b88aa114c12a84a90f6e16a44d28609135205ec5b782550dbe1b8441a800102ba0cec570483589ea01342e147b7878e1eda19dc15516c509ee4d88313095220bc4d2823d16da09545168a9d17c217cc13d833b15b91cb62208595141919de03d84e08cc726bc331814b13561b7c36986e10b6a16dc33b889f1352254c6418b250c421a7233bc5b70bd619dc4d6883502a626ac0a4814f15c200042db85eb0b6a227c2d489a5018e0eac45089a90ad211846548b1f147a01d4631469d8d2a1d52331c9af0b6a16dc44f8bb11351052e22a86df0da61b84127872d03be076c0ee85a9134a16cc2db85b5135226c44d7889f12a62ec42de88390cc62ad418b8a3d164a18840478c3b0d3a1d5435f814b0b211cb64d7872d0dbe1b844d485b5136216dc44f8953176216f455a8b250d3a25c2396c0c702f6136c46b872d13491156063817b190a136c50381df11ae1cb44d24449889211544dd4ca19352159c5454a079356321426d85a9134a18240f381e9140e16544d64a07990a136c2d489a513521b845168a9d00022b842cc89ae814312cc4bb8a0718f60282642c9a9135e16d44d885b70b761b7c2d489a5047a1b4c5d885eb09aa3212645c6bf08c231bc2c84c8580f62d044d64c73822e26ea0b3c779135a110401f816698df269c0b8825d009a1f2a1e7c9af0c4e24441e7464f9522193a28ec51d0a6e138a41ecd1d1a6622cc58888bb195e20f20fbc05f03ed31b64518bf1924e23e25f4c29505062926451892714b11fae20484fc89f725d427d8a490fd5181662586050fc633e25efc63917bb18fc69f499b939a266a3b5c9b1112e1d823aec76b0eb912364d8848d09212e7e4268aff10ae031c4688adc96a31ca45a8469f82aa054c34f4b73895a023c12e81630226024c2324b35825a029a56ec9a50b22322c2324a5f934e114c52f4ab98b4201144d644a78942129a147c4ad051d2a1602489a6941b05cc51449ff803e006418b85c5141927b61de8b668a2b14545ee80b1153e2edc4ff8bde930712cc4c14511935a01142884217960a085a04ac095134d24ae54289a88d1f28ac49544f3836a))) (q (ReplayFast.packedGroup 6 0xce190807715c200040198461134e22844d6458f92ee26ac019807715c2000447989a707c322844d6403380ee25dc4d585b3126e29b406383e103c607945708775000223cc4d38c0b0d46097435f83c90706249c08f8743141e1a043e986c7135a31bc019832a87c325dc4b889a686571d343fe431d864a2aba03bc31d135e01dc31089a8863b192c354407792ee26ac49c893314da031c4d3825d063a07941958c810b1e26a40aa80770d9e185a18ec9a702e6136c242831d135a11042ca8c0108750c764d383e1114226b203fc07300fe0c740ee8b149913269c12781df030a322265dc9a708ba054c678825d00a632ea5f1c31317c5332669489f68aa30a142208550948f291c4d84bdb97b626c25eecd1910ba2f724ebc65b0dca3322168c2d10f9122264d884f90b9d1e6e4448c4a8127021404989d6805b312c01688670f3533c64d3805308ba026a028c461006e0142673c9530919331e040835c986b0df41bc895889b30b0426c843a8733005c1cc4015802a004c61a4cbd82e6008c00f801b08a63262272c9a50b521392599c9b1133a29b45994c89934e26ac229816498bf12cc4ba84928c072d6c5ac8a750c062e32624c5c508ca0a4c1b1475393521bdc3a94bd987be0784243891a970f274422980ca923f273448f4b75875a0e745dc4b43935627444d3825d1696054c0858abf997613f2523c3d3190525b6575896c941f1db45ba494d89be271a2f4c16f0bd1221e44b875890fb0c5c1b483609047276c62947db89be283c3ed4791934e05bc3c84663934a16a45ec458b852a0a0c4a6443593661bcc21a42498492317a14bc3c91102279a113c791134d086e2598cc6802f086c00b845d134d005e6738311052e26b2008c017002226c41ed858a8437089c10d89a719122c4a2eac747104505964d387971686059403144bd847e132c22284bc8aa70c4c23084f51969152643e888710ce33c22a2c4a9170d0cbe3638aa6846b30144ed41a38932126c4dd415791021d0c3b487c8817314ac2a9406180c205bc4d34061935201840ef89aa80c328144d380b900c226b42958b2f074614cc27a832f057a2362030c0b90a562cbc59882af168a01840f08cf51102269c62486e90e0a26b40ab82af168a0784649850482af12bc0ab823d0ba2115454289af093a2adc58088db09c21ad435340b981722acc33140db81b603ba0abc4af071a32cc2ea880909e2151204dc9a702a62afa030c3df0136120c2388157046a032423d866315660abc5a2852b16622cbc4d689a7145a1de4019859d009a05c4006859514fe2ee465e88d113ba2dfc19f80d705ba239c0d186c705b2240c03089d119310b76011801d17c5068e5bf833f11b603740d1423587b613d20abc157046a13d416e80b91566198a23dcc470a92307a16ec7790a562cbc51689a6846b055c27a82dd046a032433142dd965e14ac05c8ab30cc508d6006815708f6291c4d489a715660abc2958235168a2cc410c86e9009a19ec4d6888105b9057e0af816906c51d9e5e98be685bb28b4234859d08e2120c29982dd0ece2bfc3258cf7050a236a67bc4c1140d1dfe2a4852c8cc726a4602877f03be198a67ac2af0a562d142cf8b3099df26b44d2803f07560d7c3d846fb935a0b1437d46f38e0e26ca0ccc4650b8a0a4c1a381990de5315665f8a03037d162662a816d02e216220e9c1d319b106c66948d191a3a34cc656854713ee155c57588bd03612f665ec89a48b0f11742c3484590ca2112675c86d14c531f66148c3e950b26c42548313091d29ee3958bf68ce726c40ef8c8281fb089c02389a70ce617dc1e48313172a12a405e80c119d2088c10d8c430cf603f45428c7d152519ce4d788970446089c4d780470bee0f244d386731352254c5d88a7b062e285c51e84008ce725c433989d108a6225c633864d0c9607644a989a899d326bc11183df018202f446f89b1134e25c43b6867319ce2eec326864b03b2254c4d44ce7935e030405e88df07be011c10d82270bee0f242f9876519ce0c5c5d889a899cf171454c883101fa0fea200c76519310fee1fd840109f9332638086e28d9b0c5c18986cc998b0f842924b71861e3312397c1c9007a1cba4a4cafb0eda1b1233ac8650bc715b42f145f78bee269c11189708bef2dc44d380ad134a17dc1ef89af018e19cc06280c1017a2cac3b686c510a2213442f8317102613c45dd88fb0cea3324380870712922da233acacb135115ee37486750ac215ea5b8c5f713620f741ed8b1294e326a43348a708fd703cc5b881fc87ff0ffc3f549ff810e27fa671c465050a0aca670c0fd02062862429c0cd10ca1ddc260885299bf26ac2568bec99bb26ac2568bec99af249c3b689028c232444308427f850e09fa663c97717d917de2fb89a694f729ec5b446378c6e26c255cc9b10952124a381c6e50e051e460a381c50b5d17de0628cc687130014011801d134a0c3c1ce82850f9a1e444d4807b0e521ba41c486830bee2adc55c819e99ab26ac04381f3135212cc2568cc299a72adc0cf4cc79352088c11589af018e1db44268cc7112e254c3348b690d8a204c2788bbb062e332610d82270be6011c3b28a990b8a040c63a84fd0e622c4a663c9b10952124a508ccb70d8e28444d64a3f935a223c1d587f3057e2eca025c04b0392070a031c9ab02a6) (q (ReplayFast.packedGroup 6 0x10c43638758900b20144a88b388a0320044a343bf86360e741df40038006140235cc6b91b1919d6093867492db309443a47419b321cec698863f0e811d0e69887419152350c58888af12d91bfe6648422896f27dc211441f8e860b421a0c34713ba0d044d2807b075a1ba42ec43058b8a0c3c1b2403380661bfa181c46111be12dc0d9c1b30bf109064938c78835b0f2443d808f02c5068e2d983a111a22ee20b0c023003a240c4d686c7196e0a141d582410ffa0c0c18281ad02c2107c22d81a317c50cae633864d0eda0084011887b09ce215c42688d10b6a2b8439588230e82240c14389ad0fa61b1c65b832a83ef01b40fb438b8ef20f241c5884c968708f40754b3d8afa269a250c4a10932123a2f1c6e90bc52bbe65789a895bf1ca44a98a84949713745254ad7817230b43c68ce517e6180c28b4acf830a28a2560cbf303610b7616e8bdc957f347c5f98cd0834b053c04fc3151715027604f809d0349249622e81b68fdf24943f745bb8b76269255ac72919cd246e48d89b08633118418c828c9567110426c4a8d9a522fe2536cb9113592936577886710e125066cc8cb08ff3257c3fc886790ce33b23bbc77712811f5e0f081df0b9e26a2014c9a7030a29840148b488d4b27444d3825d02a60124521427b8d4a2dac3504121824209ea295c52b0fae2f2c05c4a4b818a09541164a498d6a1382521cabf134d21d660289a9171e21d43d28c1d185928fe1228cd28bfb26a43ae85fd08c6188424a4095812a269a35cc6390d7234fa0dbc9a700a609540db4a1d93d62f9a04ac36d06d202523a5c9eb18590ee60e481c50771029659680a515a90dd646d874b06e3236c1b8837512b10ace1428c3505650196479806493ff26ac4798b4a903312a414d881893eb12a434f49cf905e26a4394862715bd266641a8a8c92eb362468c895f17e622a45ee8b111a6632b431c88af18a119be05c8c2c80cb097456080648a1b2fcc33740658952269c0a9808f13aa07fc0b180650a1924e61e4887b0a89142e029850a8d5f1abc4c549339266269a49bc1cf126706fc2e1814900921712498c87b101a2132495c9a90ada25845f2491f88a62f22434c05918d10abe15787d71796261a061c8690185059e3be883510d61aa40b349158efa20d44358a8d02cd0e260108388910b322c4d340a192ea02823fccd070ff12156683885490e3341c438473b9a0a21522a4c73b0a9121f639d8cf28dfb1bf42a4452d987a14b243acc3d183d145628a8c148017145400540b18162304a41ac0b118291df6058800a8a5714ac3be47878a561e1a157c2af0ef91fd63fa89a682cb05944d5469d8cb632a2031c063134d00e60b78038830302340c0450d8d3a269a13bc4dd0a190036006891e82af0a8c0ab427384e609da0a1ca4d0285208e3b48834836b06d449547b7991226aa3cfc80114851dd6405887c8e7330dc4d84723901627fa384c6e9139d1bb666189b084df09bc4d246c384b21eda34ac31519690cb6259832c8d032e244d846418d0226c2193cb7d1361005619380148a9732f44d344bd875212f21cbc91510da0e5a282c8810bed13fe5a28a3b0a950ed64488ca4815703245e58515015619043ba8ab286472f2c28a80c9182a1a544d58c1b0d521dd4442854c84f300d466841d5877a31aa061c86b0185059e62984fe8187208c27f40ab982a2a3201ac0ab10f200d45db8a9f0162301460980c913b502ae01a8bb7153e02c4005886b180a304a01ac0351796145201ac00b180a304c435861510f2311c4ed80ab018600d406189b102ce21d45a282af149500d64d589a71362075401a82c109be0e8c1918bc083ab166c4d740c383aa137406141d58d5226a2061c1df03a900d601a81830586030a0b3cb310a56292a055c279188e26a4055816684f32cc42958a4a82cf26c45258647055e2d142d486a903be1dd460e8c29187e30c461987390d861bb43b68bb914aa14145a1885f0a1e23f44cc83b50e1217f456540ab8e46311c4d486690dce1aa45a280ad0756292c29580ab166230746148c3f186230cc39c8ba317de1b0c11e827902ce311c2ff85d10ee626ba13cc8810b66191c3b68cb917721414384885f133209e2391c2af1495059e0b3872310c226ba3cec2af0f0d1dd6157852b168a21045984323864624c2320cc150c811c9e4e1868c8c8330440e8459b912e1e52282c53b0b3507560ea89a68157196c37382af0a5633d45a28b310e0a141444086410c8a17ac055877a8db70f4c50646a99356306c3d28c7c8d4701e4075469580163054435468191462ac2027cb451476013a0b6c485029e05b41ee83e3170e303230bc61d17361ff22aec2c30ab916ee11e88f483771c440dd458f99ca33b43cd455d87420af401f80b48a1b0c9459043e180fa11920ddcad70ab904be53a812f0f3a06ea019c69511460f840198ab513ea2b3a1f0c9270eda229a16ec85d0f3d00ce4d38971135600cc16e85b70b6a16ec2d489a5124e1db4278890507c226bc50e8a3e87c300cc4d585a9134a23cc45089ac85bb16a44d2800107c223ca019c9ab0066228c49389a704ba143418985b30b6a16a43b6850f1492269436d800110261d0c1908b510d0225c416e81e3191514364518033167a26a2019c0330b52269203bc0530a1900ce2c78977135600cc4bb8727134d) (ReplayFast.packedGroup 6 0x195c06b415f90ca16a4374867509c904ae0b9825b00aa04ac38285df135504b616682cb0bc504ae3b6805d10ca16a44a589ad088205cc374856d008a096c02a867b0a96044c16087b114d63132089c8650b52252c57a80cd109e298c4d889ad04b6015433d84a9189a071446d87c102c60a4c0af808b033a0bcc06e8803135d011601f80450cc50376173859480bb017418983170d0226ba02ec05d01ba0e744d640dd8eda01744d683a9074a03741d685a914c621441e481c50392128c54c40db99f633944bf40d181a2036a06ec05504b605bc33d40cf936212a41e9882e80bb01744d6406793622244376405d8256019c4e8812d01ba019c0d781c50392033c165825b0dd2017439482df04b6015417087050226116c5b742e1835e096c4d584ad03be07ea16fc8db0f9a001403d86870f520a2c0ef89aa825b26c44d786811026205457d406781ba27ec06782ad00aa2dac03389b1135e1a0440988150bd613c4174406784b6015452180dd038a072406782cb0dd20174394806711b61f34002807b0f52054c4d540678936096c02a8a43038e072c0a989ab0e0a044c5b784a7078e31ec023811480bb0374473825b00aa0d0c1a3828511b630ac02e806714f21c1407785f10bed04ae16f8281025a0b82089c08502560edc08942e19362096c02a82e709520f4c58984db02fa2f6a16fc0dd11ce04b44d889af019e0b2c15686e900aa0d1c27587290936126424e86870c4211044fd81c904b6114c2ef89ab0e0a262c0028c9914e2139c26c420b935612b4034412d84b6015406e89fb135e254c06782ad025a0d4c16585df13561c143488c610a7e14643a98510832313ac26a412d81ba26bc4a9805509b627ec0e281c904b60b9c22985df07a626ac39688b708aa32642a28073076e0f1c59c40dd84b601540b7867a81af150428840cf935a04b44d882e10b52096c3748055041601ec06e82c7032219dc394868306aa0b7c2f580cf01ae13bc07784f90bce16b20c8c0dd02ea096c02a867a81bb082c03d812d136216a4374816f073e239c33b8729067a1a0c55b89af164e13541fd85a101ba06443638681112e24fc2f543fb80f6096c02a8b34873f05bc12d80550cf5082e09689b105c227641cf81c9038a1f344d7820b1362096c44b85bd0d2226ac0438a78873f096c02a816f0cf50d4e4d886ed0a46205444f412d935a1b5c09642df80f60e7c2ec85a110be0b342f283530c1617ea0c8c03f082504b61fd89af11ce27ec0e281c9025a0b8421f819105be176c633825b0dd2113c47887f513561c14359807b0b5201543e089230bee03bc06b85d90b4221b436045db8d8e1d6216fc0550f9a0d1465582df001e2c4c50d808509ea1c6a21fc3fb0cee26bc17085a90dd2015421f807b093a189c30682cd0bca17ec00288db00ba019c2f885f70ce110fe1fd8677135e239c4fd81cd038a072409682e10b52096c37487cd068a32ac1058287104610fc1ef88971136299c61384a90c1a15843958b3708d2032c27a8bdb17c208ac398807d08c110fe473820b104626bc39489fb073e16a437480550cb2183433f8717104210fc3748c670b52113c365885f0d4e176a38dc81f08c1183624e85a1156e00fc11e819e87f7096c02a816f0cf504b64d683fb135e183433b88e7038a07242d4825b0dd20154023817d025a01ec3e68cab09ea0b9c38d412d8e52110412d8055150e0b342f28ba501de001409688da8c1b05cc12d80550cf50fee4d686d707f5182e63080050a7e236c30680670c15037606e8ad4963f07140e48b7d16e50fee1fd86770e5226bc22085a904b61ba402a8b1f00f62cd45434b1f87f619dc24c849b038a072412d80550f9a05cc2ef8b1f14e12cd616685e5174a001446d805d00ce17c42fb80ee950f12742d08ab70c4e2a1a411c085166919de47385a904b61ba402a8343068e223403d82850b42236c2f2812d00ba17c42fb80ee87f705cc12d80550cf50d060d38c9085c326b41fd8b8b07f6096c02a89af05c20b1c32581750b521ba433d88e706820a1c27085610e56208a170c16f135e16a412d86e900aa28fc33d82e1068207240e283db050a119433b872917112e2e19d89ae95e305d433d44d988a60f4c26c838c87f71b5c1fd4a71989a0f1c1db895887f726b402a825b02de19ec2d48a3f06821ba41408285135e236c17083df07f633a453882e708a605f45218461080a331a538c6770e522e244d886ed14e22e2a33bc67706850b8602a825b02de19ec2d48a3f06820a1446d89af05022b7c5c889af15be015412d816f0cf60a1446d82810dd20b9c2208b1302fa11840398af10eaa1d4c112820f156e2b3c170819e97232e244d888970dda29c45c5c6f1112e16a412d805501961fd447d8be11356241c39887050e02184c589811510be252a5c4c05504b605bc33d81c503921ba4270875500f6158455b862113fa003c59b8b130fea26ac382811516fb0f1c1db8b6e8e3705f460484608cb3096c30886271222274432c871b0b8529c63748aa914e218842b08b3696972adc554caa918c51046206841114852ce65b789fc947f269c0b788e70cf50d06374834109d61ca434341d3968a33444d6895f0ff2180c0e9411b8106047c08d4a138ffe2d52264c9a912c213842648a3f0d0925465098bfc849b09344d6443187be))))) (q (q (q (ReplayFast.packedGroup 6 0x26cc372870105fe1d54343856b144e271439b8466875f225c3b6890311f61efc3e086c5042d0ea63d187af01950e6e3d38ad087230e4441043998c12269212bc91104ad0d8e05688d682c3058457880ca82c3114c0b981c282370c8412e81530956091c299811b0c22237c3b6850f02ea19ec0b088da848f114c1e9824684f726ac32d85790d6209ea19cc6e50e021ab438c42ff858e0ac4371425f8b6a24c212bc6e70c8e309a123c173156502264d2803f129e0f740b7823d0b02095a035c9ad03be16a4005808900d6103c12781530cb61ba402a86e3030e290c33d845b089a071c25e80ed14dd0226035840f135e1ba4123800b008e196c374831b19060f6c255853311be0034044807b1492325a12bc7b511bd091e32d897912a6225c37183a9128d07ce02a89d1148501ae02a89ab00d626bc333866502a61b7412783e280d7103c4d581df0956054c12781f303f6002c1238a6b008e26ac0ef84ab02a6093c0f981fb00d5091e1cd853b145e17dc035841309822c0a035c00b135a0e7418d824f02a6103c02a8acb030e1f2c33d823909fa12f40ca88db031a064c22d87b1050a20ec61a8a7f00820d12005c2471796103c2d483c301921454005840f0826091c32d8acb058e095c2548313030e01540a981df049e28fc521867b00d60ff4344406b99062c846498b1e80171aa460d800b081e104c123865b15960b1c12b811d002e161c4d682b510320142005cce50826196c56582c704ae1db4251863f1a3234a4189800b10d61e946a5811d1b321ba402a8cd110f226bc6c4825f07a636e420b8c25161a1aec5cb863b113a2c4417f8257095216a4189876d030e11cc2f5821f075a095422a80d700d60ce217fcde519420bfc02a8da907da0fa45048a4285ff0bfc57588af1a8634c44af82c115a6018455a8a2a84bf0c4c12b89ad135e2f2c00580c90a2a21ac66888790c7e12a468c8d290cb6352c3748adf04be095c3b68187192617ac12a80d70cf63134621425f9bca02642498ca1145601843bf81e915a63364160854914461cb45268ced1a6222a46dc8c4b1a861bfa123c9af1356077c0a984ab0eda0c4c12f86690b56291c0b786dd048d097e4d58153081e0154565824f030e07ec5f0867b1692236c1d78a3c84af139c1c642478df2093c5f0411d839e0e6418984a9048e078432d8669152a12344c989ab09361264203840900aa05bc521861b023a097c0e5880e848f26b42078acb030e0e6418984a9039e015425e89af06c6107c20383ff0c360864123825703962c8c24c880e86c7103c56582c70826321c4d5815303be337210fc5eb109d073e4d6840f08260e6402a89af087e0e6418984a900aa054c0ef83cd0cd216ac26a899307de101c24d849902de264452186b704be07240e7895906c62dec10f8ce2887f26ac32d8acb058e061c643841f04aa0ffa20fc4a906262ae410c8a3f08221a2204cc099001d0f3620781df08260e6418980551596093c163818707fe19ec6418a010bd6295458f439989ca10fc4d689ab0cb6103c4c08985094e196c2098acb063e1a741638b05114a1d1c2ea8399124e21ec20f87d3079a119a272c43f0636139433481e11326054c02a824f1485139618d81df049e054c255840f00aa104c56582c7030e290c27383ff1326317c5a88496887f139418989af087e054c02a81df049e264c52144e59356103c34e880907191366178887487c306dc1f044d583be18f2253c9ab13022512252c25d13c50d1e60e834687f7262c1fd439989ba0e7418d82b707310b863d787c705c1128e2d4841312f9113e2f5895311ed0da61b485c5096a2d5a21fc66915790e7e1cf87a51619105e6028c0e873f30bc1cf44138cca192c565440f80ba196c4d5815304b61b54333866500aa26bc1f1c3e3170e290a08dc0af02350fee3ab846681b71ebc3e380da87830af448443af871a32cc4048afa87530b1c325860085c333ec17040039502000a1cfcc1d184a0ab4296439592a622da130c4a5078209821c0cd39070234ea160ccd905810e1e205840f09f90d565b78b7e868f30bc4b64343985e0bc2196c78b00590ba62f78b4485cf054c22e8a4285c3339462c420b8392239c1a389fd050a082c46d42df8cf607242a242c190fa1fe2156cc05185906be275849c82bf346441e412d9246242c47e412b8c82035c4f189aa82270cb434640d787920ef457f40d185820e7446c40cf8952326a05fc927114d01763b680bf062e01741878bc6817f26b402e88650b5202fc06785e50bda1f543b683a310ca16a442840cf8eda1ba402e856d00aa096c05f80d10cc60ab42d48865025a318429f85190a2219442a1870f01ae16c41d7811300ba16a44d6844102561ba402e856d00aa096c05f80d10cc60ab42d48865025a318429f85190a22194c067412b9362267457a83df08a6052a089c51f11fa113c3e089230e1a17dc20b80ee819f136c2b686e915921a0c39480ce817f01742d48865017e179438285ed0bce178c3ea89ab070e0ab4444876d035d02fe02e876d05be04ac4d685a900ba2194096825b00aa252c170811305860af405f839508c203bc242815f055a035c63084c10a7e216428c87c10a22194447e411382de044c02e42e185c2137446c42e180ba05bc08942df977a26ba0d7c8650b52250c42840d7855a) (q (ReplayFast.packedGroup 6 0x223c1cc81e1134a015455288dd0eda095c4d6890f02ee00fc57080cd07921ef443b887f020e2bec10c820f02e6228456a80970236015c4f3411b96561cb2083c5630d16132434b86930d5a18b207cc835046a1dfa027c04f135903765038198816f22bc6f28c02811319ec0e481c508aa0b7c0848adc809f0e6402a876d009e14e407c89a5073208f402a80dd011205d405b40f9934a0eac01f81e1170e08f410c8a4302aa054c0a489ab0e0a05bc2e1822303922ab42328005131610f431a8091062627d205bc9a5007e0eac43481e70aba2a8c05b40dd82ea192c027853b14aa139c02789a500aa08f4030c9a5007e11545a0807911b619ec08380f8809f1db44d283ab0732015403083df1132046c03083df134a0eac01f839900aa013c22080dd1419013e03083df0eda26941d5803f073201540278533063602bc0af804f073201540ba81ee82bf2e1c10c820f148603a40a4814f0b2215740af411b935607940f1815304ba1cb40f98c6702ea046c0e08533117202bc2c281d31919057e13e80b4809f27ac59889a50f0e013c5a28a1d02e230146078bcb0ec60bc46dc87a500c2226c44c8ae1112e0f7c1cc883513b61dfc51d876d075600fc13c8d1903c201546a5811b170e086410783a918ce290c5a0886919f61f1c3e0815502a605240a7807b00f23394189884d1836222c616863b09ee288c4af81f118361e946f28d990952209c41489cf1b121a845db86b1180e07e466d82e102bd07c622a84a90b2220bc35f833518e9046e4d283ab02ea13c412f845503d901863b681710732269402a8061135607940f1815304ba07cc0b081f1023626aa0f8c1f104170f4c39641f19356054c12e81f30eda01546338cbb058e192c0e481c5127226ac0a989a5075607c40638c8d065611520f8c1c513560974189884d09ce2c7c10540618eda01841238bbf134a02bc1d5803f073207c4030839900aa05d40f741f18432083c3ac88f903e621a4363814f14fe16220f7c533134a0eac0f481e709ea07b446f8a7f03a70a0418c40618f4a0e6459889a50f0e013c5a28a1d106a05c460289db0efe303c51d876d075600fc13c8d1913d601546a5806105060a5423482c7056214dc5c38219041e2f2c5218b4110d21d8c0a98149029e01e446f82f1183629b4230872d185a0ad41408db9177e1d6457d84f719ca2edc36387c10a92288c60381d319a2213431d8cdb17e60b8468f82dd1a6632b42ab8639116615642b28de508ea2a5c01c40619a9633440f780a307321db45df8061166226943c3804f168a287441a8171180a276c3bf8cd910fa34641608a3b13d62edc5e58db9018e1b7c13c86fd0c761e940f084a9062618fc37083a90eb223e467d86c70f8e0b846728d1d03e20e546f28d8912ea250460389e90d4a306a0f8c9a5075628f464686d883df26941cc81ef114211041e98a0d057e13d20f7c399166226943c3804f168a287441a8171180a276c3bf8d190eda2efc03082c119b22edc5e58db904f21bf431d8d4b0f4a28ec4f581e10c7e22a40f789a5062612a41d5864b02ea07c40ba831309521db44d283ab00aa097c51e81ec83e307c443d8a5683e3015451e81ec83df0ea447c821919f61f1c3e082e103e633944268d1d02aa054c6998b63183617ac2738c071bca34a428640dd8432083c43480dc83db08641118c8d0cf505c64d6839903da077c4d5402f82e200ba0f6c1ed134a2fac0f689a50a660af454e41ed954a26940f688a108820f4c50682bf153907b61cc81ed03de01540f842578dd6243446441f1934a28b40f488df05b107be16582cf04ae30146a58bcb059a0ce429b8b5d054a1e9402a8db919a207bc44d8897113237945ff832883df33446dc876d00aa258c0f88de51a962f2c4d2876d0f4a25840f08c0506521fdc43d825f0eba2fd44a8885b126a118c431862103dd0ca65988787168a26940278a1d106a08d43bf827900c2152466c887d149a2edc51d89eb1a52077c10c8223183603bc603811f0f1607e46258d890e8107c63b68801075e216c1cd41ed934a07b45f589a503da14cc15e8a9c83db33441cc89a503e2120c243847107a60f6c0f68a2d024907c60f8839900aa0b664d28a2d0432079c111816f09ea03bc33d832904fa0a5e0e2859083e30e644d281ed11420afc54e41ed8eda269401f896103c20f8c0f68c1b052e1fdc43d825f0a0e1d745fa895110b624d41588bff15f6218c0f842979a5226941e18de51b7209e43d28b310f0e013c50e8835046a1dfc37e8d4b0eda07840308cd910fa293414b889b11322b8406687ab0f8a1f0467d8ce510062bec676855b189629cc6c48740852f269413c8b310f0e013c50e8835046a1dfc37e806119b221f45268d291b721db401f805517960f3436382d91206362467c860705c223b43a041f18c42248c0f7c4350bfa1a1403d870883db1db40f0805503de07b40f88c6b03e60a5c40180cb019a0e0c163864b0b6a2b84367868f0e561cdc5fd43e38eda191c5df8b6118ce22643e08b92879b269413c8b310f0e2d140278a1d106a08d43bf86fd00c2336443e8a4d176e34a451d803f13d63014603878b005a215469888b3119e108c546821903d2079c107822302de03bc15d8aa7023e33945368bf287871db44b081e11002225c518897310b6258c1d7890d0736) (ReplayFast.packedGroup 6 0x35c43f80931366236c5a58b0082c71d6437189d7170e1b1c38384010eca17cc049836d12720edc1e3894b15b61f4442f83e70de62aa425d816282d3312c6038ac082c7256463f4127810226ac33489550a0225ac37489af04e216a4356876d1002219412b8963163104660b780c50a660ef426e878f057a2d9a088c9a5047a09bc51e840081bb192c1804081810226b205dccdb19da1e6a040c16f135e01fe4d280ad0eda19a42cd8953112e2da411e86df012228f422a8317176101860b789a5015a095409089af0eda200442d866912aa277c4d280ad0b36225c4b18257177a28c44b98613047a00fc4d9807f0dca08f43638acd0db22adc0e6868d00c20ce203fc7591482240c37083ab019a2ab41e487bb1932085c189898902c501860938570801300244d6400b861e0ef454c4009810203740058009112e26ba005c00b00c226ac03f88ad0af501fe00580610176020451785f700fe08544f6407f9356002c030866900ba28bc2fb808116ca061c02a8a1b022200042bd4009935e0184005866900ba01545b28187049e19ec0e4815309fa28fc3e584b1145e17dc50d80bb061e05a403f8b7b02be0a641fe8009139a11840c688e080130184005866900ba2d940c38055145e17dc50d876d0cd2018402e800b145e00244a9859d049e2d94374818700aa054c27e86ef03e61d7c51f867b096202ec187853912061b1c486838911b6021c03f8b7b0f120a641fe86af139a04642304169861e28f4232415f99aa2dec14c89cc82332f143aa4081935a01840058081037a02ea040c081112e26ba040c00b00c219a402e89ab01760c3c29c8b650dd2061c02a89af12a60464106820f179e328433d8467031a001446d812b001e29fc040807316290466030800b01760b0c15e811180160184334805d135e254c3748b650c960bfc0ec800b00c219a402e80bb16ca061c3c740dd80160184334805d0dd22d9405d80dd135e225c4a983a1061e192c17f88d909ba076206ec9ad00160184334805d0dd202ec17f82c3057a04441c989af153a1a0205dc66900ba324c5b24097807e06e2030c0610c8e03744d74061934a01544d78897012e04640304097847a1d643638cb7033e26b404b80bb13a2143a05dc153049e062a04bc00b0a72269404b83a30cd208f40cf8ab712a626ac05d88f5155a01ec342898b000a236c36c40b5934a0e8c14080b480c326b400580550c9a05d432589af112e19a44a985eb00c104ae326864b03b1018603084ee823308f44d241158cd21c0a04bc669134a045411e831700aa05bc05689af12a6225c04b8b69043a26b433d803f039207141af8a3d08c9045652a800a8223104c2f540dd9222225c3ac4091912e2db464c8a41135a1b1c647400b81220ef400583170cd2212c409881509e2036c4d280af047a2db412a89af12a6225c0658a77029207ca048c6690016204c40a84f101b602443b68a7d135d036e02e8aca8123352c00588010eda204c40a84f10122378c4d78b450f3a2edc157883513d6131461781d1134a28ec598863f1a3236e469480cb135a33445e5827909fe30141cf81b501b61bf466c8d310c760b8404ec8ab1a8612da048c9a50016204c40a84f10eda024449d88fb0d8e200422a846f062e26b41d58a0711b61b62048c097135d002e00588a300aa02441de80dd134a027463589ab09ba2ac206ec3bd1146015406284a513562ac426e811c8123002c45180550eda037404881cf04aa2ac4095822312e10376005809d135e228c5d88b3f090225c2005c00b0eda29f44d7400b81ba002c048c66900ba1ba417f816f00aa16a43b682550456035c08881150cf6024446d897b08aa13e44ec84ee81bb05bc4d289af0016225c5d8848112e202b4563896b12e611bc23f847d0cd2254c4ef8055023227843b68383188a258c06e89a5015a04641de83c90eda1b8442640dd82be07240e281cd01ba169437286ad0e021c6409386708233269402a800b135e225c5d8847f08fa19a44a989df0232310c12a867a82bf225c3b688fb135a111c65b82ee823727dc5c2400b80aa19a404e800b077a03140b789af061e254c44b8bb113be024c22a88db04aa19ea005c00b0d0226ba010c023004229b2083c2a5054e2b4a073c2a905562b4a00dc019003629b204ec9af012f05bc009405b99a20b02009c01300aa016c0a98097049e177a04bc9b10d02204c40a8afb049e2f8202dc05b1356004c53489b112a619a429d8353096601544d2868103460c5c51e81ed0c1101c64d886690675016e009805b135629a44d280550d021dac18b84b30432088c51e867b052e03ba02dc609134901664d8897700cd015e2088688809f346431f855480872a2c20e4013812e004c02a824f05cd004e4d68097134a004c15b8bea80270e644d589a5012e00bc01f804f124e1ee446e805702ee0eac0838173198a149422b801300b60164021807108e22b9c19f816901ce323404e8ac4820f26941d5888f19ae284414084f4812f0e640ef89ad012e013c1cc8055111e091c5d9817503dd025e4d6839904461b7c4d2803f009e1db41d589ab0b32015408d898107ca025c0b9845304f6127c50a86070a96041a08dc9a5009e2374493876d02ee0eac22a8c8d0db1041e1428adc812f1db412f887b111e162c5d986e114ad015e0278599124e))) (q (ReplayFast.packedGroup 6 0x2460de82ea80ff26bc3348081004a254c44b8a6f025501a612784b102a601a200ec081004a12c400e8019003e002a00ec081049e05d4012801d0d8e110c22289af112e01843b68a4080c312c40a981bf197e17cc0e388db052610540308b70803b00fc040824f02ea00941ce84b102a6002403489d100fe00740118293050a2dc43b687fd07920c1a03fc8db0ae901a665f85f3001501064d28041015e0092030c4270776203a020c9a5007e05d4012839d0102054c03086c7008226bc44b876d148101060208aad032a093c0df40418eda0204012806100d2111418784b102a601040e481c5038e236c6248293077601fa020c08102a601842218175088a092c3638041135e225c4a989a5007e19343258025061e001c33485eb047a19f43188583102e277203fc3b308421052034c15302ea0a1446d824f037d01864d2802500c201e42dd4061808200941878081096201841fe8b4680c32694012839d010201840ba808102a60a1446d824f037d018601f81bd05d501064d7889700821b1c030876d14810186020844508861b1c4d7889712a626940ba8025073a0c3c04084b102a6106c1258061010e2e7403c8831026a04dc1dd89bb084a0994449834880c302040a981750962097462a4041801202040128007135e225c4a989a5007e05d41ce86690eda22040de892d05d616241768287048a1fb43f186290721009600380810962054c0048aa519262ca452a8b790eda22041278813135e25244438b8712521b1c03081530cd2093c52189af121a1b1c44b8953062e04542d984b10dd221040b7885f14c217cc65f86cb11ce0094020806902be07ec5d78ae708d2121c6668287086500964d78897062e12c40a98c55083601a40af81fb11d22ebc012820f04fd018628280608083239c44b895311b61f3434f82850c2e01040c880370eee237c0ec4065821a2a62030c9a5007e08f41af85890c2e16040ae88db167a06fa003c0070b3626ba003c007135e01941878081011e0ef441888e704ba054c030864b0c9a17aa030c06102de06fa032c007135e1a0408c89ac80c32744633400780c2020412e84b102a61db42d4816f000e0c5c4098815147a13c44d689af112e221c0658b8712521a9452185f30802013454c85c502be0edc1e3894b13ae058c42f86cb097a12ec5e64007810212c404780610eda035c50c8299135a16a43c9866902de09740a989af12a6225c563868102e22754473867b037e013422d844d148227fc3d38007097a03b2030c081011e12c44d28065062e28f403083a1077a02bc557884b1062024c646836b00fe2694057825d02ea246422d844d0cd6090c04889ae80ff26bc5c3838e80c302042588065062e28f40308d19168a1e745db82af106a27ac2628c2f03a2269451d8b3104ba18fc0a98d991b7234a46a5876d1026205427889af1b12225c0658b87135a33443528a43179609e402684ff180a0e7c0da86fd058218ec698889d1a862c444578aeb1b42231403f89e9193236c452d8de30642237c0c3857c80ff1b7c0818a1680cb26b44d2808102a601fc0c5830f077a14cc555876d135e1a045c383210afa01920c5c07f134a020412e81530eda26bc34080cb170e0c8422a86a51486013446f85dd0afa17cc49c8b9e80ff05d403f89ae80c320044d689a50102062c4d78681064226bc34088970102023c12e84b102a61db45dd8a43009a237c4e989ff0afa01820c5c9a50102023c12e8175135e01843408971064211544da8bd9110a000414c8aa306b22d3c1c540dd939a25c2069c76d10b501864d786810102023c12e89a50cd2255444b85010962054c030830f03aa0ef4057831d155601344168a83038a23cc64b810f01b20c0c41d8479143e0374069406180c226b20c3c0010bba296206ac04d1399034e06a80d3033e06a421881b282e7014c22e85f305bd0206040866902de26bc4a9889702e22da422e8a3d078a2e542004171862e0e9a040c9ab010203bc4d741698c06301a07ec8a31636162c32585ea81df1664451858b089d0206040859b135d009e024802701dd02060408897135d02064d68669010226ac07e870516ca19343258169135e254c0ec4169810203f433489ab0e0a2d9408c8c9281fb03f418783bd172a1db408c8169135d03f64d5808101fa058c4d7416982de19a44a9868116d2204c40a8a3d09e22e1c2004119861e0ef45ca80c50a6609540b784a909ba12f422a811913da26fc20088db0476083c15e89f9089a19ec62b8c4f0092022c1f8800b08c2050418141638eda16a437889630d021dac409881512d625cc278875913ae22d4365412790be1b2a07ecbb7153e2d1415788350d5226ac3d28c1b0efa21bc4f58bcb130e30bc6128b0d0a9a03f43b680811a9605bc093863f1a321ba46cc8ce50cd236e46948313095212f422a89af1b12254c4b18163047a08ec5978c05179e32846168ad309ee222c02d863b113a05c45db8b45055e27ac4c38c2f184a30b427b86f10eda352c6728db90c9619342f58cd115fe035c5188cd910fe024c4b58ced03f227940b44171970e33442008cd914ea024c6768c07076e0f1c6258bf3133e06c20b1c76d135e258c3788455097a12a42d4831304aa05bc37480090cd2058c3b689af0de2115425485a9062605bc374864b0c9a087c2f5885f15fe) (q (ReplayFast.packedGroup 6 0x223c3ca4023983a33946948347185a33644d08ced10aa34c4467401787ba0512004c0070012005c4d6400980121db40118b0b135d008e4d689af176e2a7c4d580090082032441a86a917961db44938177000e26c431f8c1b0f4a1df443789eb1a52223c0118cd712c6334468c8879008a2cbc05c8c2f184a2c3435d863b113a346466886e913620c4c31f8d4b0cb61e946728de51b7234a46028aef185a13dc66c805b19da34c46a188af0ab236245758a530c7227dc62580e7020e2b4c5c6898b145618941b6882b0e52282a030cb4502d1011648685a90dd20c4c0b7865b047a2b3404b8ab70e5212743aa85d10d5a1acc36484ae8083001c4d889af0057269411e816f0eda249c0bb803f03422adc189865b111e008c66b8b0712c6025c4868729093a1d542b786ad0d661b242fb40238eda249c0bb865b111e243c4018257160e258c57e8afb01a621342b1887f008a26cc2644009801226b400380168013002432386e7000e26c425489ab0cb61e9460d8ce51bca36e46948d4b0eda2f440968b450f3a1df4437863f08aa26bc6c486270f2a2d845c3802b17960f7c44c8d1917a62b7c5428ae1143a127441a8c05144e0d443aa807b0d52303c56986b5184a2c342a6888b0c76227401e89a51662008c12a89a5015a048435383ab007e119406f814904223152011c763199e1d2c27b8022807b1acc32389d70cb624841cb86f30d92217c257402b8c8e1db409686e70cb6189c63382570f2a2d84494889915c2033443b89b3092900264d680070012005e1ce89b109ba05bc19284a9077a14cc22a8c7b11b2100415e850317b500264f58bb7000e26c425489ab0cb61e9460d8de51b721db44d78d890012319c5c3892912462f2c19180c90156005c0b788410b522b2c5a289d704b61d944c385f3185e30945868455127217142a28401095e033463a83b7078e217c43689ad137a00ac25e84bb165e2f342c880b3029e1afa00bc9ad000e26bc004876d170e26941d589b1062612a40b780ad022100264d68db9000e27ac004876d0c9a192c2d4897d176e2a7c06488350d522f2c6c489af183626ac3d2877d10de379401e8db9000e27ac004876d0c9a192c2d4897d1a321ba44d8863f176e2a7c06488350d5236244d78d4b1b3226ac32d87a5183633946f28d2904f200fc1d580411652141420b85d119a2309435d8b0d0c762e5c44e8b1100c2005c54581f880c322ec52d8db11b422bac4578d431a62257c073810713161382020c3ab007e05d42548455015a08f412a8027002e236c23284010cf615d458080f113a2013436381411206154c1ef89c0807b2cbc05c8c2f184a2c342a6802a806f012433d402b819227ac5db8bcb017230bc6128d191a5200ac5db80b913d63014616402b89ee152402d8d31005618ec455402b9a9618fc66880239622339468c8d991a52016c66c8d3119da350c21188af13ee2bac6258da10036041c46288ed1871005e03c811f168500266f289ad176e2a7c06488350d52306c4d587a50efa21bc5e58b31017230bc6128b0d0a9a269431f8d89135e352c6cc8ce51a5200fc00489a5075600fc598863f179636244d78d4b1b3226ac32d87a5183633946948aa512c22d1451d8783180a1a3c27b8c070a92288c66d80bb149a33b442a889d1a622c444678423115e34fc5758d2d1b42231452d8db11b5236ac2178a81157d002668c8009047a1b44282835f0ade2a2c6028b8d03f230b444584f70c76016c3a140099a322cc44d2863f19ca34a45a28a3b0f06301427b8c070a92288c02d8cdb01762934698809c800f02042588009002e2334003816f0102093c1dc81530b5d005e0038081002e01da004c007010219a43ec845d0536054c25889af07be10544a9817102de093c642878112320bdc550400782de1db400389af1146249c4a98669010212c4015800904ba023c0b8802511ce008c024867a80471714637808f04ba2fa449388a712a619a425886e91146076407787ad0046121c4798561030d00ce18689ac8047008c0a381f5096a1a1a015c76d134a26bc01580071146249c5f488a712a60204334894303b100ae0038be9124e229c5bb8c6d114626b41d5866912a605c404084b1192603f407781d90066097404789b5064221341e481ad1432221409e81590fe50096653895a803b16fc3e783c918b9001e4d680070b3626ba003c0250056009404084b1000e07240e2800a800f00740038081049e05d4082867a80570204258802b03920714005402b810205bc53089d118ce26ba00ec081004a12c400e8019003e002a00ec081049e05d4012801d0d8e110c22289af00c2225c3b68a40803b007400380410b3a05d4326864b004a0204334806900fe00dc46d8193050a00ac1c44037935e01fc01e8037010200940ba8069061e054c0468037007a225c4a9866900820204374824f0c9a192c012809103b20d3c2e2830f0962046424388df06d2024c40f4119869e0d2c18784b102a60f041a688f3021e07fa048c669000e0104040864d0c9600940de8090811b0ef4046402b900e00aa046c36110620a6414983fd07e202342328461028205140f5816a812701ec343409196ce1db444085eb163a076203fc07f135e19a4040802502ea254c44b8069025600941ce808101220204012830f09620ccc13b83fd168d) (ReplayFast.packedGroup 6 0x8fc1b384491232007201cc05912e2001c00281dd03b61cb2015c0f303e900a60148669000a26bc0038185135601644f989770d9a26b4220803b135600a40028007135a14942e08185124e26bc33489f312ee1b3402c801312a623dc3b680a3134a1ba4015885f10da20fc2df87c915de2f3c14e873f08ce0b9417182db0fd20ce42d089b30ea201ec274836f007100ae01589aa807708f43048475012d00ae003876d0146252c4d78255005500e6344846b15cd00ae0208058805326c42548007000a26c4189848b03d2079c39689ac800b26bc00384db043a08944d88953005612c400286e70c4e00a44d780050c4e1b9c00384db1362254c334802b096226b41158225043a08540318b330cda0c5c01c800709b626c44d7866d000a019c11280810caa055410d4039934a327c1d58531103a07dc01d8755028e0222014cae50302114c0a9829303fe00a425a8c62800b001c01584b1044a08740348093044a087410a8007030a26b422080690fd61cbc02e802b135e136c4d889530cd208ac002800709be136c4d889af0cda204c40a806712de259c048805c800b26940378ad5165a0eac01f8ab719de0d7c2b782fd0aa21de42ca80390d0a03840a680050516220451a4093830214a2034c05d005612c4034405d844a25c4049802b011e26bc00384b10456133426b8225043a0614031805d15c6297c4d28c9704d6088409d8c72812708944b889ad042a001c397802b011e26bc258822b099a135c112821d00c62b94571845302a6325c149826b021e119403688d3076e2f32015c9ab00562f444d589af000e136c01586271362018c4d689530cd208ac26684d7044a085402e89a511422bdc64f83ab0d2a03942308123029e106202ec00709b626c44a986690b520174144829f0546024a02ec0070b52136c4d880630c4e1b9c4a98669010231c459d8b5f00ba25ec2b0811280bb2594231876900b900ae4d5800709b626bc01584b30ed500ae4d5802b00d326b400384db136226bc0318441042a114c26f822b030a02ac0348c8f19262102015c00709b626bc4d5802b09661daa015c9ad000e136c4d889af1356018c57b822b01562edc54f8b45055e20d43548441042a1cbc2298c1b19a2254c33484df1a96378c26684d7044a08746c4818500d2323c37487db016617e460681bf013a00ac09f8b2f031e048c1d586a2805713b46728d1915ee18fc3d28bb7153e1df44378879055e27ac2298d99030a34a45e58c0d037e027405c8a75010a071c09f8c2f180a2adc55d8c2509e6301c3aa807b161a1aec5118cd901761ad431d89f700560dcc44e85570c72151c4cf8996816705240a781a508ca01f423040ab809a05f204ec09f08c22e6464d40938caa259434c8352812322442d4876d124e13c45dc8905022a049a046c7650015022610381fc8093012448f4081902a1da42d48669102a204c2f5896500bb01743228af880c314ac6078c250c7e346469480b9185a13dc1608cd91a6233b46a188af132e18e44fb8c4b00c21e6a03fc50b01160142035c2930ee901a651e81a50afd018e26d80588027047400940579b6200ac57640458a5e1e32019c60305a5007600e802506620ccc01985c480830c4c5ca80ce805734a44678d3100131cec4338854800f001c4d8800904aa05bc1e28172801b006c64c40098012003402089ae804f239c0d383411602171406c81fe801326bc00389b1004e0c4c006888f00561ba40048153124e077c12784ad011e2fb42cc858b01021584231815700aa28fc02b4027935a00ac374800902a605bc00389b103be093c256806917da0854115865b0626009c031402b8012054c4d78009000e26c44d2894303be003466f802b1359003600480071362077c12784ad02a60034114876d00d616cc4d7807f1752011203fc009011e001c4d8800d00d601fc004824f03be2d4c26e89af14aa0c5c374876d135a196c114821502a6018c02486a503920582040c15303be093c2568b5303fe196c35a84e080ff0024127800d042a08ac11480071362137403581df165223444d28837011e11540448b6d15ba01340868017152501ae00389b10012054c0ef84ad011e2fb464b86b500d626bc373865b0c4e1e541ef8adf0ea901ae0048007001a08a4115824f00d6009c4d689b106261ba40a981df095a2fb432d8229042a018c4d7406b8012001c4d881df095a023c64b800d0456093c4d28121022e0c4c00880071362003400481df095a023c64b84cb09a6054c1278bcd089a26ec101820108aa1192031c9b1095a077c0478c970022054c5f686b50996134c031846d00d615b4270406b9856115446d846501b22c02031cadf0eaa2adc58081c512b20edc3ee401184da08141048900801b26b4004824f000e26c40ef816f095a018c4d28313091633a411c823b047e1244034859d02a600340de849916ea2d9c52783bb00fd00360318009000e26c40ef84ad134a0c4c2458ce900d222043b689af02de01ac374801102a629540478bed192e196c42086b509c201ec2b0800d09e2237c1d8804d0f92274404d407f936e2f32034c16f0012054c00389b103be12b45f6808f192e1ad432d86e90022093c189848b19d226bc270807b001a237c22a8b1718de009c5c140638012001c4d881df06c501163238795170e0f7c2bf80628083)))) (q (q (ReplayFast.packedGroup 6 0x1e144548a9b1622363403f8d9d0c65036638588830fdd03566dc878481a71db45f840cf93a20592041c30b0106082464b40bd82a612ac3cb857f175502de5878008816b293458740af815e3102059c3c7137102be1bc837d137502a66cc8db11b6636a46d589ef1b3a10bc35c400d801a26ba049c8bb012502460338090814727ac3b3409980ba026204ec89d13462c4405b4099813214d2044c76f011102663c2805880df3634037409799a21bf2049c0670ede024629380899b6202063c2806080ff153c45e40758a9e368a038caeb117901be5758da280d31df443540679bc6231a031cde3108d01866f1879880bb379446340599bca1e62021c0bd07c100862d780208027004c4d3401184c60042020c099136100f633083948077134413040398626128201ac2e7134d00c649289a6804f09d4139400d801a00140388943004d00be02688de80572dbc2f0402793560014038800d005626b429984dd0c1207a446f8005063e196c26e8047077e29ac43d876d0a6609540b786e909ea000434e84f1081e2e1c2f9876506360e740f381e909ea29fc1e08281051a0a741798c990fa22dfc013867880570014038800d135a137430481e703d208f40b780af06360e8401f8533102202d453f88df146e0c6407a81ec800710b4475842f000500a60e685c2804b26ac0a98592801b003432680050c96139c43d876d0dc22132010cac50382274464a400d8eda00344d58005005201c425581530196274412e8a43124e013412f8025000a00344d58153124e01c425589d10642237c4e98460801b1db400680050c961934273887b0dc22132006c65b0052001400685a90dd22b2c0b789d7047a103c383876d005500363b68021001900ae18f8ceb14c6174c42f85d108521cac47d8907159a1b2c4d98ab712ae1a32010c0290196095c00287f712c226b401f865b10f62d3442d875d17ea24d417a8bff11a2188411e86d30e4d00364d6816f007e0014038800d056a00bc12a823d194602a444a400d800a26b4014865b006227ac5e58b310f0e2f4c5f38c05181e20d44ed8a3b1a3205bc01f83951bca1e946dc8cd1006a352c672876d18ce249c12f8b87001a1db45c383ab007e196c00286e70f2a011c12a823d0eca1cac2f9856f15ba16dc28e802a801b2edc05c82f1073e1aec5cb863b001a257c11e80470eca03a44f48021189633b466c84f7036a30b45a28c1b01ee026a010cd191a3a36244a0400d80420032018c0470dbd00ae31180428053001403884db135a22841e98441141a0afc26d8a9c804f1ca451340259356078c0fd816c803b26b41ce8bb4802711740b785b8800f33945a28c4b0c0a180c3884005800e004c0028453030a09541e989b10cd226bc4a983df16d20f6418b87651936152c3b8808500ca0d7420284fc802700740028007135e004c31386e707a626c4334895307be16f41ec8815102622c44d688a1165601bc4d5875502861a445708964803b26940098007000a0f541e989b10cd226bc4a9845307be06142de85a907b22054409808112ca15cc34c8b6b135603544b84013800e00141eb83d516260f4c4d88669135e254c1ef818516d20f6418b8a3d002608f44d683ab114200fc0528b2b0b2201d40754013800e00141e989b10cd20f7c01285cf0c7e0f6418b8d19135e254c5b48d4b168a1e743be8bb7055e20d443589eb003a36641eb83d5162609546f18d89030a34a44d28b2f135a334403f80ab19ca2cac0458029002630145158aef03ba1e9460789db15a6306c43c8c2511162c3431d889d16222f2c3b88061004e0d72014c00704aa00141ea83d70139009e1f58da8804b0ef41878b95000e001412a83d3136219a44d7895307be2da464d401d800a100c2048407000e0f5412a83d3136219a44d7895308a60f7c6528171135625c451e8689139a0db40268bc8802711044d5808f049e061410789cd0e5e056c34485c5068200aa002c005004e001c2298025135e254c334801d0026189c0c289ad112e2da439c8bb117420c5c01f828710c20eac51e834504aa28541b6893300623152002c027000e1edc00e80ad004a26bc4a980130c4e001400389ad17422f4401f828704aa04843b9823d0a9618241d589c308ea2f8a013c9af11ba004a012c9b1095200140038313157202640f4872d13590076014800708a6007401389af12a619a44d285a9002600140c2876d135a225c57b844116d2244c5068923058a009401e87528053004c46e89ae804f26b44d88005000e0c4c2548ab9013207a4396401d800e028c22989af003a254c3348013030a225c4908b6904b617cc046401d800e26b412389b0802700144d78007030a004c2298adf003a19a44d68897088210ec15f82c516d200940138007030a114c00289ad0882052c4d78adf003a19a444b852502e21bc43748b690eda028c12a854b0eca1dc454c8adb0792252c06b86c510be204c27889d701b62b2c1fb87070a7a1e843bd85cd0851009e4d2823d07562cb401f80ad0e5e20745568a03029e06ac579872c804b26ac1278153139a335462a401d800e114c0028185136212a44d6844108760afc162831317b5004e01489ad135e00e40038185000a00a44d685250882249c04789af096209543b6801303be0c4c012849704ce007404782550426009a00ec7e50492) (q (ReplayFast.packedGroup 6 0x33b404c80890125041e4d889af12a6225c5b48171020d04f649b89a68277254c0b88b26826f18bc4c088e5124e223c51241358ace2a2208ec2550ace15dc08e84e106de288463a8b1280f3269c5e58078811b269c5028255016605bc08880c5011a002c3f085c9089a071411f867b01da013463a84f48253071c1018128825b103420586888257269c0ed81dd031230ec230412382463662093c0c70b52172204ccd290c7e268a030c04f00c101e64f5866e809f34a4027407581d622bc6cc885d01e2319431f8d89013100de45785591b12363403a807900961c4c0338d99006d044e04784b1192d024e68e85470226024a091c9a700a609541e2816f006204441c38a9882432cbc05c89eb188e0ab43c6411f9362254c1da411d8ace17d42cb411b956a289a08cc5670d09045e68e80ad81d622bc694863f015904460b78110822b2c4c12a8232822734a431f815080ef031c2cf8076821f0c4c2548107934e014c12a8a3f15d103d646f8c8280ff2a6c63288c300ba149c02c87851b1201fa078c85d17bd03ae31f88d481c318fc4544049809a026a00cc0190091036e4dd80d1876e245a064c9ab02a6093c25581fa8163312c08d40ad9a5a036a054c0c5077d02963fb838c80af015c3c2409181763472044cce50176312c30181ba80c3363c030408780b60272031c30f09be0342030cd99118636746d980630a4e1c7c03040819b1e01d203fcdb10e2602a203cc07f012101ae6688516809701c446187131b3100fe405838c8037230c25c400d9362204c4194007800e03844d888010101001e4d780e10036093c4d88897000e003404389b1096203d4391891a801b05bc003801b02a6093c22e804b044e32142328007003603844d8808105ee01aa003c00700f208f44d6803f075602b408f80ea800f03844d889af112e006c006823d02de1db40408815102626b401f83ab000e249c0448441003a1cbc2a8893d0df610e415f899a8113001c07089b1135a020418b80890eda006c6608b770d8e1b6446d84b1147900764888bd4800f26b41d5803f0036093c0b781530962001c22084530c2e236c52f4007815a26bc0b7823d0036093c07089b1112e1db44d680890102204c40a8873176e2f2c6dc801d1b32334418b863f1a32254c52e80070b7a22042588153011e28f446d81c1004204344164007803600341278c051b1227ac0708c47024227a4003401d803612c44d683ab007e1db407089b1135e225c11e81bd0039020607089b1135e225c11e816f0102246a044c0e1136226bc44b8953047a05bc0408838803b054c4d6816f003a05bc38a80ef14820224530401d927a111c5208a6111b6187400e408983360baa040c0ad14b9017e230809f175900de6ce85271b66020200dc16f0036072401b401b803603844d889af112e26ac01e866112a62da448d831700be1714574405f82de00c200dc9ab003603844d8897711461d844d7401b935e03844d581d7135a03844d889af112e26ac330891b062e00f44a98b690eda043c078823d02de00fc1d5801b165a2b54052844112ba09343d888e7111a2adc143833d0e2e23bc056881d01d62f3c02f86790f11006e66880e104f2006c6a589af1b1234640878bb7153e36640068c47019220d43548c53012e18ec60289b1135600f431f8d29113a2c445db8a9f019220d43548c531b72225c68c8ce5181e02244ca8da91b5627bc02d8cd9085e2a044d18ced115e312c3b78d1d118634b40338a9b020e149a00dc9ad001a03844d889ab135e00f431f8d291b1234640878bb7153e366411e8c47007e09e46688c0501621aa462980970c7622744a689b1112e26ac330895316d200f43b68db9176e2a7c06488350d52314c31f8d291362225c672816f181e265402d8cd9134633b42a3801b1a3a34b4519876f1186019c29380610f0a36c46d48dab085e002c088c1c9006d006e0b78c4b00360234005832f148102360b782550be60232087c9af01c226c44d580f10cc21db407b862712a62e841438ac2806f095401b40f181c226c44d580f1114625dc3b089ae81e303844d580f103ae26ba078c9ad01c226c44d58661135e0cec31f8d291b12346408784391b7236643bc8ce5001a311c13c80f10726043a078cd4b01ee2edc0648a9f106a1aa462980970c7622745888cd1172e03c46d48dab13de10bc540895f134622bc3b788c300ce149c03087851b6636746c68a9b1a5a34746258ced19b226546028c0e81e3003462380e1136226ac3308779021e10e44d780f7176e2a7c06488350d52314c44b8d1904f2025c31d8d891b323014044cbb7153e02c43548c531a3236e44d580f11a52032431f889d181e2c4404440f781ee26c2087c00d138d03de44b80f6820f01846c687851b3a36ca07eca23016903de5fb86491362254c5fb864303b1001e54f80b1168a0abc06189db18a6025c31d8c0f19ca352c4d8898709b2016c66c88a919da2c4445d80670a4e01843c28db10ede22bc4d188d51a5234742848b31000d03d60f086610a5103c64d8897901e102264ca88bb00b60222078c0f1136103ce12a8ca281e3202c19340ef850e26bc3138953085503a64d8880b114613ea044c0671346149c457808881cb0184293409991522a6c5888d8d118636746d9809881c300344c640df80f627f206dc76f1b62) (ReplayFast.packedGroup 6 0x21740358829104e133c09740ad934e02f44d489a50016015c05284dd10f60e340b782550eda0c4c6a584db1b72281408589f908ba33446728107038a20940104057965e1e1c5db852b106a269c4f58bcb017230bc0e880bd188e314c034854d135226542a489ab0f4a306c0b782550222002c26e876d134a0c4c6a584db1b72134c2658a051b3234a422a810f0c7e339400e8d891446227458880ad165e1e1c5db852b106a269c4f58bcb017230bc0e88c531446007c4f48c05117601e402e878d0a4e336c05d805700b102b649c854508ca00ac57f83b714ea042c063859f024e169c2d18121168a08ec0958c05017601ac4cf80b7036100ae4d389f9095224e42a285c5076e1a2456d83fd00560082017c9a702de0954005876d09b628140658b87005e002c4d284dd0eda269c088825502de2e1c2f9893915fe2cbc3c38bb70a5620d44f58bcb017230bc0e88069017a311c629854d0626352c26d8db909a6132c50289a9135a02b45308cbb0fea36246728097180a136400e813519660ddc40480a51a32016c070806d0b3e169c1e58b450e56197c5928cd10c5633640978c5b01f902b64d487a50016269426e876d134e044412a816f170e17cc49c8aff165e1e1c5db852b106a27ac5e580b9185e074403480bd188e314c2a683131a96136c6dc8a051b32306c4ca85490216031c2cf85a70b4604845a2872b180a336c668887d149a0cb405b80e1025634640568d1d06ee20245e180eb0cbe2c94457862b0ab201fc097885d00d500be4d58025019e00bc04d406d9b12352c65d8ce51a32016c0708b110be6002c4d2893915fe36644d6885119a20eb466c8ced1a3217cc1bb8d89134e071c65d813d022620943e8813913de27a44cf867900da0f4209cc8bb00ba149c02c87851b621dbc45788d51a3a312c1848a6d16de30aa041c08314d903f64d08d1d01d622bc07e4135934e054c12a816f0be604442a28113076e00445e6412b8ada2584509410b965e1e1c5db852b106a269c4f58bcb017230bc0e88c4718a601a42a689950a92306c088800b04aa05bc2f989391a9626b442880cd19a20eb468c8cd9058218ec056810719ca0ad402980f3006e2c4c2e180430bd20a1417d819503261ff2083c9a702220ddc5978787176e14ac41a89eb179602e461781d1188e314c034854d132a152468c863b0582038466c8c1b135a301403c89a11a3a03ac4578d8901fb3664588807f0ede217446180030a2502b60708d19176e002c6cc89ad165e34a4087809919ca22bc6c485590ede301403c89a11a3a2e04056801b0006013a05ec9a702de095400584dd0eda269426d89a9000a32cc1c6880909e22bec5c380fd0fea026c02680fb004a237c05e40fd9352269c002800b09ba1db44d28cb3071a202427885a919d6136c57d89291246298c42f86e91356196c4eb82f50d3a26f4207895701ed03ee491892919660e3440484f10eda16a4531885f19d61ba432d89d705ea26f44ab80f78eda298c27087550b9a18842148bc2817b26ac0a9825d09561db46338b8703be1a9454781fb017903be2c6830481bb169c57c40af8eda244426e84db0e4202bc28d87ff11322bfc34d87bb120502be3b6872114f614843b68721122223f43ac8a7b1136169c21487c110a501961e98064815700144d340a7800a269a052c4dd0149024e14280ae801726bc4d489b100160cec33081e112e2269a044c9a71a760dec1c0881b12b20082039c9ab04a2023c38e84b1077a25c429985d6800736a46d589ef0005019615c845080c32004392880506de1d1202fc0c10155002e00589a7000a26a2005c00b135100de4d3816f01e62c4c028401d99ca03f2005c9a71362002c0f0866112e1002e4d8800b112e26ba005c5cf0015003606e89aa801726c4083800b0eda003400e89af112e36e431f8d291a322cbc3c389a71796028c41a8069188e334430a89eb176e02e461781d118a61bf431d889d1a9633944d689b112a6258c3f8805f19b20b046768099006e2e0462586050c0601844d387e717962cbc5db80b913d626942ff886d180a30b460e8613179e1bd409a8ad280c32d146028c5a80bf27ac6238c0509b10076006854b003a269c31f8d291a322cbc3c38bcb014620d40348c4719a218544f58bb7017230bc0e88c530dfa18ec44e800b1a96041c6728255135a36644d889a5135e36244a9889716222da40b88c9b14ea017c5a28a6519b20b046768099115e1dbc6028bcf037602245408bf31702018202fc54b134e044454c83b704aa326c04284530d8605bc3b8806300ca042407d814f0b8602ac0e5805f00e62b9c053826902722564266823080c7269c12a816f022217cc52185c5021a042c418401d934e26ac0958970801b26c4077876d135e254c44b891b01ee244400687f1079e28e440a87fb0e66007428d84370e6a24a43ad8983134e06144a9817116d2269437b825502221dc42a5813b15320eb44a581430795002e08389a704aa26b46238cd113620c3c1de8063172a1db46dc800b135a018c3b680f7135d002e5db89eb02de04444d78953112e27a43f88b69147a002c46d81491b122f2c59780b9134e1e1c0518c2f038218fc6948d19106a01a430a81d118a61bf431d889d1b32024c5a28881021620b40104093965e02e46028ce5135a0bc443a8cd90582))) (q (q (ReplayFast.packedGroup 6 0x9540b780b3046608bc0148b13002e003c0a78545031a040c0e04025818a27b415e82c309ea08cc12a89a68043269400580030042137401f4021801626a40018481134e25c44d7800312a6002c4d689a7000a1db412a84d309961154240847708fe11bc4d2816f022200a4012800f029e005c2328a990b8a24e41db80d70d122b6c4008021185606344ac84c70bd20fc40818a42804b269c08889ad0016095426984cb0006120423b847f08de26945898051004a11544d3808b00fa236c64c89f9089a245c07683c915b60082012c46108d2013433d8a3f038a2a6406b8801102a204c0128ae6805f02dc08b4029934e095414c8c75027a28fc2268ce100d5009603d8b54803b139c43d87691099000e4d780290016269c02380031356009433981df01ea0f6c060864e802b0c4c25481e703d2269c12a82b508ba014c1e2829b05762a440db867b033a0be2004c9a704aa0ad4548822d01e62c4a001c9a90f4a00546a58047188e2cbc3c389a71796028c41a82550052002c6cc89ad134a12f40b787df180a276c0618c53006e3394024809703be079c23d8c1b041600745118db9005e000c060804d0b9219ec50d8197176e01e403f8d19038a095425483130166002467c830914da0b5416b83548007012400584f50002269c12a8029008e1f7c46f89a9134a00545978d991a961e944d684bd006e079c1058db9005e0c7c62387871796028c602847b03be306c0f0876d15be362402b8d190072031c0018bb70a361d4c3b68ceb0196298c42f82f480072cbc3c389a71796028c41a89db18a6030c04b801d00b603845888ce51b3226b403c878d19b6163c68e80eb00ea22bc3b788c300ba14d402c87851b62000c6684039935a002c01c89a70052095425480b3000236e43ef803719ca311c59787871796028c41a8c0513b6314c51180c3012e00740b784bd0f4a26942e489cb0616002403c8bb71222065c28d867b00aa0374395846311fe01b430f407f8eba258402b406d93a205544e9400999ca1e3466d858f0012347403a8bf319a1015e3b688450ada1972017cce5188e1e1c4d38bcb014620d412a8c0513b6314c23d8a230186025c00e81df18361f7c0b781111a5212a4189863f0166362401780c1009a17244e5867b032e0dd45db808500f2015c3c6809d19b6163c004402f9b1218fc18984a91a5213d463b8c7506da0cdc4f4802e8093002c4d382550052011c3ef82330182237c55c4037856a00da00ac029134e031400589ad02de0052023c9a9134e00a400589a5000a1db4023838d101a20242788b87009226944d489a7000a011c1c688090d3a103c32d85a9001600a43b68a6310be20342788ceb062e21ec37489ad01f62bbc63383d300be11040328acf13921f2415f873d024a13d4394811b01ee119c3f486f2809326ac01281df01ea060c0244047935a002c01489a713520014023816f002b269c29981110636095425483bd13da010415e8461024a2f6c27a808b00fa005407783350be60ff41b2402f9a32021a014c9af0016137401784db134e09543b689a5015e0c4c48889a90dee352c6dc84d3099628140b7806d19660e34404851b08be29ec2d3852109c6309c02a802880db269c59787871796028c41a8d19001626b4694810f0056001431f8ce50d52311c6c4816718a6025c31d889d16223014607899519a234a468c8d9900b6336404c8ced115e1dbc461805d0a4e01643c28db11b6636a46d589ef1b3a10bc54080b080d70144076402f805e26ba02bc4a90e9e03444cf4051847608da021c4a9127215142e283c515b61f22017c00b09ba1db44d2831309a6132c50289a9135a269c088825502de00bc0218153005602941c6887b1012014409382c9079609143108cdf104a015c0e2802080af044c35a875509c21ca406f4051965e1e1c5db852b106a269c4f58bcb017230bc0e880bd188e314c034854d008632ec04b89a50016281426584d309ba0c4c3b6802b014a346431d8c0509b2016c070815302de21ec12a838d011233946c48d4b09b636e44d489ad19a2336407e8079183a01440e28825004101465978787176e14ac41a89a713d62f2c05c8c2f03a202f46238c5300d215340218cbb012e26940058a050996134c26e83130eda00ac0528d190c7633946688b97095601445368083047604a2028c95f01c2054c0b7887b04aa0e340448cb31b1200bc6a584db1b7226a44d68cd900a203f44e88c0514c6202465d89a7176e2cbc4d28113104a20a441386b50f920b1c1bf8a570cbe1aac1748c5b16b604bc2e585c70c310146005802b134e05bc12a811114c2026c02a806c805712ac4d3816f04aa044409a8113011e113401580110402036a021c02f165e1e1c5db852b106a269c4f58bcb017230bc0e880bd188e314c0b782550222002c26e876d134a0c4c6a584db1b72134c2658a05135236644d58c1b132a1e9402b80a5071a21ec4048d19015a031c2cf812705920f2c0908b45048a08ec2428621070a301402d806b134e002c4d682b500a211744d3805302de0954088800b135a269452185c30086072c1428291186a024c1f6842107ea17841d281ae80d701ac0a481c5104a0082035c377165e1e1c2958835017230bc0e88c5300d215344ca85490c76038466d89ab0f4a306c4d2858f1a3a03ac457855900fe) (ReplayFast.packedGroup 6 0x2c25e852b00261e94623800f183630645c78c051b1234a431f8b2f0f0e2edc295883500d2269c4f58bcb017200bc6238c53002a339451180251622000c4d7871300122d1400987a5135a01e43c68c21002202644578033153634b40148ad719a1003e18981df0056134c007402599ca00e466889f080233394610802c8017043c00189a700261e7c0048b450f4a19844d7800b134a1ac42b3848916362e9c4a9876d16ee1b1c3d9845511b5002e00189a719a226b458d8ba70086352c00584d3140a339462389a713d62cbc5db852b0f0e20d45e580b9005e314c5cb863f1a5234640348015097e362458889af135a12f41898003134a006c6028bcf06862b4c5c7895f13e2026460b88af1a5a2a6c01d804f17e62b5c0dd8c1b16b62d640898135026604c400889b6801726b44d380431a9618fc6948d19165e1e1c5db852b106a01a44f58bcb017200bc6238c53002a12fc6c48b11135e339425e8003134a00fc6028bcf171e2b4c02d89f10132305c4578d2d153600ec0278ad71836077c0074009800600243b68a45135d00260098003135e047c44789ad01a62e9c4d380090c7e34a40058d19165e1e1c5db852b106a01a462389af0006334430a80130eda223c0698a0f134e27ac06c890d179602e40178c530dfa12fc6728255174e00944d6811f097a0c4c3898d890f4a12a46028343171e016c4f880990a8e00d402284a9011a292a022cd4b115e00cc54d8d2d008a30b460d81df0c1e134c015400980a605e41e28255097a0c4c254845d1032002415a8ae9172a0dc4230814f0385010e12a84dd018a27b452587df03ce29fa01ac1050202042451f841106b5002e4d7876d12c2004c4d288650ada000c08f888f01b2167c4d689271102034c5078bb900162434062801f134e038c2e484c317ad009600180130f3e26944d78953134e1db462389eb165e2edc2958787106a2f2c05c802f18a605bc68c8661135a047c25e83131b1201a406c863f1a521e9422a810f0036339400a892711022ddc6028bcf097e3344363890d0686038c5c7805b13e202642a3803509ba009201acd4b115e010c2698a0508de00d460b8d2d153600ec0278bf30f1a30b460d8113026a30ac096844d19961192021c9af0006269c4d68cd10026047c0878ce513e2301425489eb1a3212f406c87a5188e269400781df03ce306c08e8c2d15a61e340228bf3009e03c401d4035935a00d44d2403f93d630141a1403595022b4c0e285670f6500ce038806f0085004e001801301d226ac0ef8971134d008e4d5824f02de1f2c4d684bd03be000c0a980c9082219ec521874d11b60fcc15940138026000c3b68a45135d004e66889a71356311c0018b2f0f0e26945db89eb0a562664629805d1a96008c03b80131362228c0248d19006622bc04c82c1068e2f2c05c40338026269c01180031362228c4d68033062e0c9c25983111356023c0bc8057013d00ce5978bb70a56311c4d3802313561e1c48a8cd11332314c37e863f1a522694009807700ba000c4d888a30092346425f8d4b1092048c0304013935a008c4d389ab097a093c3c8831302de117401a8013008e025417b828e804701746a58c47165e1e1c5db852b1332314c4d389eb19a233945cb80231356077c4b889a680472f2c05c8033115e30140114033988e2cbc3c38bb70a5626646298ce5172e18fc69489150dfa269c4f5800313622f2c05c834713e200e458d8d4b183a212401989ab011e000c4d3824f134a167c584831702a612c4031840d025a28640868a3e80672d1401989ab011e26c400188a30eda093c4d288650b9e20043eb80490592215c19380d7018e000435e84b30f86028456c831508c100ce68c80331a5a2a6c01f40438086013402c8526807702044d78d890e26012c01d405d934e01cc4d64045982e017467d80e7008900fe4d78d890e2601c4037803e809326c42258af480770134024803a80c326bc6c487130ede01c401f4033935a2cbc02e8033182d01766728090807f00fc02680e480af273456c404788b2094c07f402d99a200b2014ccd1005100ee01d8dad008e149a028c9a702fe03ca026cdb101a901266c688ca808f36e461140439b72017201fcdb900cd00ee6dc8842807321c444e402f985e0742016c02d10a900a60168d1e804f1a74055400989a60022010c4db00c9007e26e80a88033116c01d40158a9a025a005c4dd0199000e001800b134e26ac0ef8970801309640134003801626b40108019000600244d280a9007d00264d480190042002c4d68819014e005400440199352000c00c803d135d006e08889a6803326a400c89af001626b401084bd0006029c4d283130eda225c4a98911134e04440078a511482095423a85f317ca24ac06f4019935e26b40058003004226a405380251a962cbc5db852b188e18fc2548d290f4a19844d28ce50f0e00a424381e903ce11ec0ef80f9180a2f3c00c8a2302ce025c68c80b500b6227404c88af0ab2346460d8d4b1a5200846cc89ad165e269c08880790e5a1e346dc8cdb0b1e2e04632801b009e00e400f89e91b1200ba01ccce5135a2a045f98cd0805326b400580211352029c25e800e8033254c44b83130eda15b44328af500c2197200bc17b045e115412a8453022a005c497814f031a070c00c80550085003e25489a70222)) (q (ReplayFast.packedGroup 4 0xc002824100aa2d22002c00513520024001811f135d002600089a7135a017c00089ad15ee0032002c0011352269c00284db135a002415f82c509ea000c49383130ef2005a004c9a7000226b422084db0db500064d489af134a000400185a90012003c18f859900160044326801c8023000c4478bb28017002c004800301d2007c4d6400f935632ec005c9a70006223c0008009134a1ba412089270eda21ec3a48cd70b16103c05f82d109ce002c32d8027026e157c39b88bf11820fea005c009000603a44d2888f0002162c3b680bf1786269c120801907ca01540114009800200144d34001935e002400180e90002269c02989ad02f205bc25e82550006263c15a8051006e00c400d8411190a19ec08a8b130ad201f423283f9038e072c26980928003000c493876d00121d2443d82d1048201540098137134e05bc01e825501d226941ff83870016000440482a1163a262c23383130926159c0208bdb03c2138458989688017000c4d3816f0012090402a8255070e0ffc00189270eda00243a4887b05a20904009803d111e03a44d2831f1302032c18982c706fe123c231865f144a1ca431088e3123a262c08c40098012000c44789ae8013000c64e80130006002408f89ae8013043c4d689a702de010c6a58bb7165e2f2c05c89eb0eda) (ReplayFast.packedGroup 2 0x4d48001000e269a000c0050002000c4d4800909b603a2004c003001226a40748004801326b4000802100120f4c0004009800226b44d48009135626bc00582c5057e13d40028001007a124c1ab8636801700044d3817b135a110451440098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800900000004000000000000000009000a000000810200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800900000004000000000000000009000a000000810200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800900000004000000000000000009000a000000810200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 52, 59, 85, 87, 100, 103, 174, 204, 207, 219, 235, 250] 0x40008000800900000004000000000000000009000a000000810200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)
