import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21642a819) (leaf 0xc758730c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x108a0f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3344684d)) (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546685d)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2e45a835) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e3346584b)) (.fork (leaf 0xc21742681d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1722d41c835)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11b806)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1101c7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec39863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x19e32c4784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c6785f)) (.fork (leaf 0x18624c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1da3ac728e3)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x10f1cb)) (.fork (leaf 0x10815f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x72064)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc05792f0)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x1b617c2d853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7a0d40e815)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de344678cb)) (.fork (leaf 0xd219c23827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be35c678c7)) (.fork (leaf 0x16e29c4b837) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d633c658c3)) (.fork (leaf 0xc217c2d81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2744d88b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be36c6985b)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622bc48831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x87)) (.fork (leaf 0x1c22844e891) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xea15429845) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d232462889)) (.fork (leaf 0xfa1742d855) (leaf 0x123816))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21e434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb355f2bc)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x10218428821) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e62dc59893) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f1a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca334648c5)) (.fork (leaf 0x1b617c2e85b) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x13625c49883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c434851) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a452889) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c31847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2744a81d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1722dc598a7) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1742a81d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63d479873)) (.fork (leaf 0x1722844c889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba15426845)) (.fork (leaf 0x1622bc54831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x20238460881)) (.fork (leaf 0x14227c48821) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb956b236)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b232463889)) (.fork (leaf 0xc21742d855) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3946686d)) (.fork (leaf 0x111195) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc5388f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x116a2b)) (.fork (leaf 0x19224444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb155b2b4)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021842f851) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xcd593242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa25449815) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61d439853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1bc33847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f63ac6d8cb)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d633c6584b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2d459893) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ae35469853)) (.fork (leaf 0xda1ac2682d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5702e)) (.fork (leaf 0x14e29451883) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11d80a)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e334658c3)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1101ef)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b435863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x19623c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5563234)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346284d)) (.fork (leaf 0xd619c31823) (leaf 0x12789e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744a88d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746a89d)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d4598a5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0xde19c2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11f88e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca354628c3)) (.fork (leaf 0x1b21642a819) (leaf 0xc8589310))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d638c5586b)) (.fork (leaf 0x13625449883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xba1340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x10a163) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ea2f45a835) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d6334658c3)) (.fork (leaf 0xba1542681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822c4578a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023f470881)) (.fork (leaf 0x1822844f891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x19a2344580d) (leaf 0x125643274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8569236)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19231c62889)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613425843) (leaf 0xde19c17827)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1be2844f89b) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1f63cc758e3)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba344668cb)) (.fork (leaf 0x10aa13) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d88b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1101e9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1b616c2984b) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee35c63897)) (.fork (leaf 0xea1cc31853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc558a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x20220438861) (leaf 0x13783e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1da3ac668cb)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b633c6588b)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x4f01e)) (.fork (leaf 0x1822844e821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d234464889)) (.fork (leaf 0xfa1742d84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc5388f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a433829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x14227c4e899) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d639471863)) (.fork (leaf 0x15623445883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb4561234)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2744d81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12620c09803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc4d82302)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d632c5586b)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x130830))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22c454889) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1a433827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1da394668c5)) (.fork (leaf 0x16e2cc53897) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1742681d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c457831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x85)) (.fork (leaf 0x1c22844f821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xba56d236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a232462889)) (.fork (leaf 0xc21742d81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb255d2b8)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a32c6284d)) (.fork (leaf 0x1021842e851) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63b47586b)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae33c63847)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61dc39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1422741081d)) (.fork (leaf 0x1d62bc5588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be33c6584f)) (.fork (leaf 0xde19c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d636c6588b)) (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x20238440861)) (.fork (leaf 0x1762d4598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x6704e)) (.fork (leaf 0x16629c51883) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbf57723a)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ba1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x114a27)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfa1d439855) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6565234)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e88d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52835) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1322240c809)) (.fork (leaf 0x1111a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc6d8623e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca334628c3)) (.fork (leaf 0x1b21e42c855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d638c6586b)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c43786d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43d875) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2d452835) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d439835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023f478881)) (.fork (leaf 0x14227c4c821) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb7d68236)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151c7)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39853) (leaf 0x131832))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a2334658c5)) (.fork (leaf 0x10915f) (leaf 0x12689c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b627c4d893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023c440871)) (.fork (leaf 0x1762d459833) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x73066)) (.fork (leaf 0x1c62cc51883) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e324638c3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc558a3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1a233c6588f)) (.fork (leaf 0xee1bc33863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1a233c668cb)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e22c457831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x4e01c)) (.fork (leaf 0x14227448821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbcd722e2)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b234464889)) (.fork (leaf 0xba16c2a81d) (leaf 0x123896))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de3ac678af)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2fc578a7) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a433849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe214426811) (leaf 0x11a804)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3446688d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11620c05803)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354648c5)) (.fork (leaf 0x1b61742d84b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16625c49883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c428831) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722c454889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219c31827) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2dc59837) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d63346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b22844c889) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xde19c27847)) (.fork (leaf 0x1822c457891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5)) (.fork (leaf 0x1822844f821) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126645274))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d232463889)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc758cf)) (.fork (leaf 0x114195) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846e8a1)) (.fork (leaf 0x15226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842f821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc59893) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63b4758cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae31c61847)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5582b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1bc33827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1be36c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1b235c6a8d3)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1d636c658c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021e434839) (leaf 0x134838))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21b42682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x6604c)) (.fork (leaf 0x16629451883) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11d88a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1121ef)) (.fork (leaf 0x1ae27c4b817) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15626c45883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5d64234)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346284d)) (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23746689d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x14227c4e89b)) (.fork (leaf 0x16a2cc52895) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x107145) (leaf 0x12222408809)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc658523e)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1aa334648c5)) (.fork (leaf 0xf617c2e85b) (leaf 0x120810))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x16625449883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xde1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a2544681d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b22644a889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d42a835) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x20230440841)) (.fork (leaf 0x1e22c4578a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844f891) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb8d6a236)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10f195) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5588f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x15224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb0d5a2b2)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a23346584d)) (.fork (leaf 0x10c15f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62d459893) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc3382f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63bc768eb)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e80c)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61d439863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc5588b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xce18c23827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1161f7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x20220430841) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1de3ac678cb)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d633c6588b)) (.fork (leaf 0x1be17c2d84f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e638c69873)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43582d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x5602c)) (.fork (leaf 0x1c22844e821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbdd742e6)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d236464889)) (.fork (leaf 0xba16c2681d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6394718c3)) (.fork (leaf 0x19623445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4d62234)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da3446684d)) (.fork (leaf 0xd619c31843) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf61cc2d83b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d459835) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11f80e)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xf617c2d853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1d439853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22e454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1a433827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x16e2cc53837) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xc217c2d84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2744d893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c457891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1101d1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7)) (.fork (leaf 0x1422744c821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11218d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b232462889)) (.fork (leaf 0xba16c2a84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2c45788f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc758db)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1922a444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021842c821) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62dc598a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635c69853)) (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61dc39853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc5582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de33c6584f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1be35c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f63cc6d8d3)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x1da1b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x6a054)) (.fork (leaf 0x1c629c51883) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba15422815) (leaf 0xbfd782ee)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19e3346588b)) (.fork (leaf 0xc21742a81d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023c4778e9)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1d439835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf61cc1d833)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c234467891)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844f899) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x13a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb6d66234)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1c61cc33863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16a2cc4a835) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758723e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f9c35342e995ba081409b804504310b9e4d889b302690b9641e843715b5047656a86ab023a0b8e35b813885c307840f1812c806b082c01a80c485bf2c5c11342dd84a204c411442d9819a00e456b42d7841604dc01a80cc85ab151412a822485a7078c03c42d190a2215c09a42cf95ba0e1c1c58b0d134a2b52164c8c9119604e2163cadf101a25a446e82c194e20aea08ecad50d56047435342bb91fa2b7a15bc9cd15c10ad6128824880d70904123806b0567094c09b42b1811a030a152ca23108a2842151c2231622089a10dc8f304350a8632a8960853b24ec49a8138852f21144dd8a10852b2c8c0df428f870a2b72142cd131a510a066ad82571ab900ae0158ad684ff266c4b0427b96de1ac207bc0f715a909e64828ade84ef070c59281bc84db231c13641539e72054c79d426d8d7626b2079cad5163203ca133ca5d1712298a132c41f16ae106a04ec09d0c762b52131ce491cbd098675f81511d81097e5198a1a84bb3d6c12e415582aa3d9212ec1551ec5093612686ac84b323c411c424d96da1aba11fc80f15c108f6327860e847728545d28a1282ab3d7c0aa8f60846708cc56a42398eea1dcc09a422d91da08b211bcaa7158108ce3538b7b0d5108c63b8876f026908b6475813484572a0c5448af0843b2b744528b931145086e478813484332b7410c8b4b070908661c48adc842f0b141484215829213b40dc42138292127a108c1df05210836493820c841f10dc20e83c5078e04b2106c92b0271082e07d80fd026d08261258b27048d081e1de83b9025908161c78395026d080e7c08f908327064c6de4201832636ea0ffc1931b7107f60c98db682b7056c66b41fb82b633520f9c15b19a507c60ad8cd083df056c667414b829633220eec14b198d076e0a58cc483b3052c66141d7829633020bfc17f195907560bf8caa83a705fc65441b782fe329a0dac17f194906ce0058c9c831f063c62541b1831e31220d7c18f188d06b60c78c44830306046154187830e306a0cfc187183106260c48c0c82f30624605415d97fa05740bc8bee833b05745f5419b959a1bba0cac81115c1064e6d880011b65062e4dd89bd0269061656d8355004a0d720c1cc23184a024e310809315bd05fe65081471945052e65e8cbf02962b8a0b9ccd919b6057e0b98ad682b7332c0a78ccc82b332346458c61163a318a005cc4f001606340c78c8702b230ec6258c5b0016063c0c08c8702b232246378c7118c2318c62b8c49032630e20accc7918ee30c458d8c32801706540cd818f189a063461f818b185e061c610818502b6057c0bf818302b2002c7c78f8d1761002e0058bbe82b305645e6418383062f5a0bfc17f17c9057e0af8bf482b7056c6024185830a304a0cdcc4f18bd06560c7818d030231cc63a8c6118c6313c62d8c4b187a064e6158c23162a30920aec15d17b204ec5ed415d82ba2f720c7cc41029a310a0c6c181031630b20c0c18d031e06040bc815d17fe30045fc8bed17de2fa45ee80f917b5063e0c48c0e831b061c60e418b831606240c28c108317061c60f4189980e000c6044187982a051460b418582b60604601415b82be056c5f9415f82fe057c5f1417f830605fc5ea4183830606147c68f8b175d06160058bbc830705645e5418182b605e45f8415b82be056c5f0415f82fe057c5e9417f82fe06047c58f89175906060058bba82ff05645e4417982b605745ef415b82be056c5e8415f82be05e47c48f87175505e60058bb882bf05645e3415d82b62f3c0ae815f1f0a3e0c5d3415f80162ed20aec1591785056e0ad815d1f0e3e145d4415d80162eda0adcbc502b32b3c5e0400b95962eca004c00916d2002a0abc00916ce002a0aac00916ca002a0a9c00916c6002a0a8c00916ba002a003c009168e002a002c0051602001a0a7c00515fe001a0a6c00515fa001a001c00515f6001a000c00115f2000a0a3c00115ee000a0a2c00115ea000a09dc00115e6000a09ccad1159a2bb209bcacf15962baa09acacd15a22ba2096cacb159e2b9a095cabf0015049e54c800a824b28fc00541239066001a090c709000d047e3238006823b18fc003411b8bf2001a086c5ef000d042e2dc8002821316dc00141078b6a000a082c5b3000503e62d8800281eb001c2d4800481e3001c2d3800481d3001c2d2800481cf000c2d1800081c7000c2d0800081c3000c2cf800081bf000c2ce800081b7000c2cd800081b3000c2cc800081ab162400440d18b0e002205fc583001102f62ae80088177156400440b78a16002205ac471001102ce2378008816311ac00440af86320012056c317000902ae18a800481530c4c00240a786220012052c30f0009028e186800481430c2c002409f8612001204ac30700090246171800080ff0b7c000407d85ba000203bc2d3001101d60ad800480e3055c002406f82aa0012036c153000901ae0a8800480d3049c0004067824a0002032c0b70009018e05a800480c302cc002405f8162001202ec0ad0009016e054800480b3029c0024055814a0012027c0710009009e0378004804b01ac002402380ce0012010c0630009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0xfb67398e8887d7392473043e99c4238da1f3ce231c6d0f967118e3887c707cc70541939b02064a1f0cd8303250f7e6ac8d6c87bb355c6b643d99ab235ba005c00b1a410f5e0058d1e83f731f40da415d83f6057462a41fb98a231a20c7cf69031d07767b3818e83ab3da47b6419d9ece3db20c3c1871a11002e0c3800b1a1506260ce8cf0830f0f5c0ea81fb03ba06240c38cb887af067467a4373833a33ca0c7cf6b031d05567ae815486273d2c18943619e8e0dca0a9cf2302a50cbe790815284033c7c10043179e3a08020ffceaf03fd07f675681fc84c33aac13083171d7109861308ec683e737340f941f19b9607c20edcdc903b507666e281d88327364c0c941b79b2206da0d6cd8f0359067e6c5819e8647357c18ecd49063334d418acd27062334440f7ccfd03af05cc67541b59922060a0b9c30d02e607bc0eb8cb3191e06d20b9c17319b90c3663d820398a231920bccbe902f106c65f38178831f080c0c781b11eed063e0c78f7e8407080c18681b11ee90c360c78f7c82a7054c79b83151e59054e0a98f408403080479a83151e5508060a98f3e83ff07fc18b8ebc83ff098476541fd83fa0c5c75d41fd84c23b220f9c1f303fa0c446ed41fd863a37a20f9c3191bed07c60f881f3062237620f9c31d1bcd07c618c8df483b7076c0f883111bad07c618e8de483b70c646f941d983b2076c1888dd483b70c746f141d9863237c20c9c19303b20d846d041d9864636ba0dbc201036e0d846cf41b7864636b20d6c1ff035a0d846ce41ad864636aa0cfc1fd033e0d846cd419f864636a20cec19d03e6062465b81da833b05cc6704183830607c40ec81b71969060e0b98cde82f306b41868183033e05e40ce832e86e33a8c21c8ea085a7269456a845d13422b7204dc14501360b4a16fc43315be29c41b8415782ae2a7c55e4079828a020403c42b585fe285c27d8adc847b051404d8078846f094409882df05b904f609e82b48013002411b4213828a08f20d3cae3151e084a0d2c29b042103de56b81a51642069a079c0f301ed02e60a680b887ab127c57143d387d62b7a1e8c0010ff90f3e4518adc879b055c2c240c7818e2b4a1e5c14d0c990f2647f8ade878f223456d43c5914a2b72094c14702510f0e1f48ade87830fbc56f43bb87e62b7a1dbc15108e50ed61f88ade8763051403c40c181822b4a065c0cb15a5030e0618ad2818b031456940c981922b4a1aac35515b500a609d802886a70d4c56d431b800a0c6a1d6c4a115c50e9e2548ae2874b129c57141ab83562b5a1d1c1a515ad01ce00180728343068456b41a983522b5a16dc1470dc9001e00382da87070e0c56e435d86ba2b6a1adc35b15b50d5e1ab8ada87432744570439f93aa2b821cdc88515b50e2e1c58adc87030e0456e439993962b821c4c6ad15a90e1e0a2860e870b1ac456a437f8d4e2b521bec6af15a90dee3548ad483a71aac56a41af8012164a01dc03b15ad06260e981af192a325c6468c8b02b20dec0d78c9502b2322c6468c970d7a31e463e8c67189e06221bdcad3020631dc63e8c67189e06220d7c1af06f60df40d78c4f031231a462881ad061a060c0cf8179065e06745f38b0717d10df60d78c6318ce313c0c4437b98c2319c627818886f3077c15f8292853b39dc14e8e788347068c56b4377804e04da1baca17172a283a197c32f17f50c4e1898f5486e70c4c7a941af835e320a0c1c183184d0c361868c34868f0ca4196831f068e283a185c1e906150dc656f8437087a2b6c1b6c80d12090dae71283971c4d0c2e0a283bd06150da66ad879d1ab90d9e73b892d1cf10d9656d8355014a0d5a1b1c2070866108a1b0cd97058636521accd691ad6356c6ae8d4f1686351a1a8ce25116e389a1a7c35915b50d3656d835d160a0d62029c0530bd22b521a5cadd063e1154174434994660b44507434794662b721a2cad301962c140634343849e092219dc29f05110cce22a845715aa18e435341b387fe24b456f418d870e2b720c0c7210e4604d20bfc13b0b79056e38e8715026904ce0998ad6829738941d38e2680170ccc19d815b0296061c65d817f0016313c0c08c5703660564635400b836605640c68c6f190a002c64f433b82e63392199cce919ed07560b98ce2830f075419981af190a061c0c68c708667326c0d78c8118ee31e464c8c8d163e322a0d7c18718da313c0c4c15d18a5061e0ae818118b105760d783330676061c0c4832f02b90cee0c18c2886670c3461b432f86660cbc56a8bf70bd22fe2199cadd17f2015c5fb432f97ee014c5fc43239b46001c6d2431d9bba00146ef43199bd60c646f5832d1bd90c6656d83191bd60ce46f6431995ba21046f64317862e2b54758845b1d650c5e75889a51d650c5618a8ae11e4e28a4792431595b62b5c79284df1e4d0c4e5708f5114ea3d3a0d8cf7102ae3dca0c7cf7900123dea0c6c18118ba063c186818d187506060d8831303060602189c30d1871060e611818315a6023c6124311862237446e7830515c50c4656e8dcf103a3742187c13f038e0702186cc31013a30ca185c08500f10bfe50b8b9714210b9617282fe8613193c3288134860f20f45118a1485ff214c42c841c85fb3c142558f0685f70edc1d68136830b2b6c26f818485f32b6c01b83b706ad0bde5088b8114310bb653a8ae085d7) (ReplayFast.packedGroup 6 0x194112405d80ba0184112455b803a005415f806a8ab339dc2028e788aaf0b9c40283d08a9f2b741a88ada8a9b38945aa8e268a97266c4b6896083532b5c0d58b09035115262178ade867305ac0b7812c81930324569432d86720cb456e884115b5130e055813689172b4c63184c2874b0c5c295848a8567094415940a387aa028c1d2446795a610cc2338ad28a8723944748134849b093456a453f85e20d7a29ec029025912c62588aee87472b5c14f83a2860b0c14571453b95b60d3c5a48356804b009401380c08a7314ac774416d95ae05b429c42c7811a0b1a259cae309da0f521cccae309da0e9211fc4b315c506562138969078103ce09983988127065411f8ada808b0114079408f811e024a29ccad709b2068a29bc4d3000604da0d1c039034509161248b19048906fe0df8b0b038114d609782a9044114ce16581b88a63383c56e8e2f1c620d446fd831882472b6c01c84db06a9046e1e3811b024604e2297c0c300ba0312171c6b505c5132e0d1806f074501c611080710449015e56d82f306b9014e02b805315b90c1640e830515b9130e0ac81b5099631da20ec207083912462bb844088c310b42304485832a2b6a1f9c23f09aa0f421f1cadf09860f220c4c48519f62b5c67481cf0312340c68b437186e20fca130c37104c10dce2428372833f11740cf41db88ba076a0f8c45d03e10cbe22e83e283df12140c44187890a061a0bcc48502f207ba0b9c179090a05ca101c48502f2080a0ebc48502f2075a0dac48502f206d20acc48502f205620d8c1b1065d054e0d88152840306c4100431783620c5a1ffc49107fd0fe624883f883fb0dc40fe41ff86e23a7c0ff452d89223b5a295c4911db114a632b865b026905ee3e8851482ef05dc0bd812c8a4f2b8c0a482488a4b194438e817e8a47194438e846c8a430a046b4451b943a2884578451995aa03d42ec811c8a2f14041db8aee8a2b1f9c38c87ca8193032458180c68a27238447181348a1f2b4c21b802f01850ad615a8ae28a1b0c94195812c8a171db45468a588a1305ac19d4507991a1af464545059e0a134c7834503935e2abc531450187220e4c57744fb932a258227ac20506020e2a278cad3018a2c4406444ef810e094c11444e995a600e422282b089cf0af40a481c089cb0dac70c8df91c05138e7178e3106d637e418c44e182aa0d8412e84e089ab20e441f8134895f12d457143d794462862005c48507ae125426a800a892b073c67344919d9a26fc7674485995e04cc65841b195c612120bccad7092205e42578ad30b9206c2248cadb036200f40bc445d88ba125456d43719d463a84223837109222b6a223c44715a513867b7818e89ab06240c3428b858a0a2a025c16f0095133e0b884eb099d01060b784c680570104015802889a727844ef813889a3199c2ef817e899b13f42768a18899732340818c8a8097012c263c02d005104361c4810d06fd131635c86bb15e1130e5ba8278842718cc10944c19416281452c44bf94522b82223c4bf1312111c56d44bf930a2b7a117c0310051060e56a86390465025e1ce813680f7025c03d415d85da01e4040822f04490026544800882b305740ac8182897b0cac19281e6895f06c401d8178895738bc254ce031c31129e78289e11e0d073e68681cf1a1d1296495862f1239128e7728ef8893f34cc69d449d9376125a24dc115026d00265178008893309e408f82ba892f20041e841f7866e0cc409641f583ea07dc09641e783ce07a4096428b853e058c14544959b7e08fc6e044938aaa2b8a248cea108763a8a08ccc8d1916044e0898119026d123e16d8134891b39bc742407b80f60ec222ecdbf032a3702026c04d08b91076219841c89173ba477e8f0e890f06cc09b44859e5e13f479844839032200c4d883d0890310845a8841c88ff34ec6a74121856e04841cf447d870a2ddc0e9411b8736046c1e3447b95aa1ad4317838888eb18d41c342f58e3e0cec56b4195832a0bd456f44739456287450c447195b6136401c8354848f0914591824688df04d4235817e83f307e4226446d8b8605fa235c7170e2604d2234c2bd0525119e01682b088cb04b41708129825e058409444638e3228cc5074185830a2b5a230c80307a1024e0498ad288bf2b5c0e5803701ed0a5614a81bc889715042258a5a85632b4c15482b0859b0ae41668aee88bb00b40b2802888b72b4c1548081018506860d08b290345115e0e381cb026d113615e829f02c60a4a225ca7515c1112656b82a9025e068a220ca71135e296a21dc44b13022b7a21ac33d067e04b2216c9b7137204d2215c9b7085320641e84427884e25bc2238ade884f25cc56d441b95a6032c58980c48647394c733431d9c56390218ccdff1c2907666ff8e1a833f067c0ec43159ac235ea189cd371a950c4669b8d50861b33b4682417382e633fa136cced19fd080e10183231aed080e0f7831d1ac507be0f783191a9907be0f783151a7107be0f783111a5507be0eb81ef1a29075e0b981d71a0105ce0da817319dd00d600c8017006a2b4a0a8c97b02a209b20fdcabb147105760ae81fa8307057463e8183061a324a0dac15d036a080c63f415382a60c4a197c32f062510367808f14880f3c0c78944019e023c4a1ffcedb1ddd0fe676d8eec87e73a740ff43f19ce63a2a1f7ce751d11))) (q (q (ReplayFast.packedGroup 6 0xada30fc8530c1d15361308efc8a6f37ec56d8add1c220dac13a43619c4a389c29b83608a6317742a685308c3b38643064619850235922d1cab109fa26bc1eb883d0b450b9e173860a80970cdc0254211857a08420adc18b02b60dd21a1c2b90685185e782823f1e0d17c656d80390be1184e0c082e7142d130e02784c28c23345c2eb460f94262e845074595897e165450b43df935e0f7a306ce2f0bb90ea61d4824e86370e3c18d460b942a2e0c50c4609966a090a111c22316420892303c12f0bf9181614283128c07381470c46019c5e177472b44e389c617722ecca710bb117fe406826a8bfb2b5c14c8163035117ee26e8aee8bf304c410244ab94e22992101c20315b50d7625585dc84070d74584835a833f080c0cf44d39e0a134c783449b8b2204d42f0817e846b043c24d402f846a070a014c02f005117de13a83228beb25a442389608be70dac6fc4275863209d22f8cadb086e0d522f7cad5133e18e41c445ed813204da2f5c76f05b71be416d44ab9c222b7456d8dfb06d612aa214c2d1100a26c42144201900a10a20a9c20102a517a64bf880d0735179e67481d689c7384456e8e051c32138a270c8d109c1084e30a82128bb3203415d44938926154453142719ab609c46ae451985c614642ec838596ee0e122e0c583133225822a5caaf08db214c2a543eb8bc211b21b0c8bd027109761b0825c863b0b4421541d78b82313c0eb427584ea0c721dfc27507d5098e13a826282f3313c2e0817882e7313c0b94203989e17041014159989e0562142c5c10509002e2e0800b1a6235120aac3bf02a909761df825c8bbb09d472245db8b8234ba2ebc5c11a59175613a8e4684bf1c645118ab1135e20f412f44e190a6138213dc27b071100c6018849e89c325b455b865f09f511c656d843708e1054e1df815309c1134e11f814d09a5068e5118adb097e068c56b45d394e2023456f45d1847e0eb218ac8dd088106b618a81ac8b9f12fc50845cd944626bc50845cb94be2e8c2d045c980c6009c261407580ea08a22e3c2ff15b91716707854d1c210efe5718f570aaa3d6213ace3b04ea38ec46c8e3c84eb2b7c1df8e3c84e309d413881368b83348c0f68d248a43351c6a98520887710ec56d45bf806e0e5429d43a59d0a0e922dec5391df916ee4278855026916e611b85b6807b00f456b45b7856604dc045822889df0aa4277442188462d4c210454988aa107a2a1c45508450f4609a854307a1122e47788e711aa1524211424b8566092a0dacc4f036a122a2dac52d1c390e962bc83a488d32114425813484d72b84511839e841b08141358500836b06d40ac850718f105f60be8468821b0834484890f021916ce09982b688372b4c07e841a85f7389417d8e2680cf019c1204211853208422d8c2bf08bb077c148405f87a6017c1dd41ad88ba06b20cfc45d033d06de22e81b687c311741f0419388ba064a2d7ca670989152e32a854a8b5b19544b889608b3f0bb453144bf897e167c56d44af888a2b7a24fc0490051106e569803308350da614c846886b335a41ac8369093d08861768a73044108fe11f84af026d14de71288c51c4d052e2578536812f3894713814b012d14de11f85368b57021c066406d80da0e9a2adc0990ab512ce57181490965093e12a824f15dd05061288141048916a627582b48b4f2b741c58b0d03190b2671282c91c4d169656e84f900a20e0225bc4fd096e285a2d1c4f915b916864778a588b3f137c56b445d9b0e0ab46c2418788ba061c2ce8d02830f061c68d459d9a1a343c67d8b3289fb13f4571442d8cb611b21a7c42d091d05c614c817106f1042656d803d02120d3c26f84d91421166e1768a7107810e7645b839d15b91666176851114c1087e04682a904422cd410f4597889616564d78ae08143025405083b4815f02bc05483b4832b25a42138195014e0f4a2c9ca670a05164633086650269163e0e681c915dd02e609b82b30116015602e806500aa02e22c6c57b02fa0a4a2c5cce9061a2b5c68b81ce887310e456d446983be11a22c4c7e30ca60e22144c29b05110ffe0bf846d07fd161e14d828883072b544cf81828b0b2c5c114452b95be0ed458b83ba87ff00f456d43df94e20ffa1ecc3df07b2356c6ae8d531686351a1ffca5b170e298a1fccc77189e05620ffc1ff07fd076e0ff83f8835b06b40ed445d830e34721ffc52b07fd09862958eea83e7098473e8e9683e307c422e81f31c19155e0f88e088a5b07c4703426184c214b20fece9b03f90ab61568ad6890b038c2ab43f381ce26ec16883f3090a0f42230c0e308c105ee329817a8ac715ec14d817d08d112462bf84908a4f2a3424985268a3303c428c449d908a1272241c84509050bd638c82f48a47194c3ee86b903a507e62bb81f8885723ac21544b19096148a250c0490ac50bf67828f0705fa12c2004c99d00110a1e571809f015a12820afc1ed02be1ef4143430d86e60c322c1c85d10b604d22c0c80d14460e6a23cca8d14bd11de23b8479025915f64068ada8af33a640fe45758aaa298a2b9c4dd079915be4d78a7114c5148e2ef85228a4b177c292456b853608921b8c37107f1159e6fd8e028ac7059426341d783ae0a140e745598ab20d9c56f405580aa016c11245619d02157e2968e9504c1157600e801505660264123406580be) (ReplayFast.packedGroup 6 0x11f456a469585e6080a0bcc1cf02f119c60c58a0e865f1c8c197447591da11d2291c9bd031608b423a41bd839606f21c2c6b512560e1226acad505a618e42914499826a135424c43a3826e115c01983a28c8f211c2e6426b85e60d6a11fc23f04d511262248ad689430c7c32343d1826a20641e8429d935e1282001c29d0006121a304c1e70cf604b2250ca73066d0cfe19f84a087c705a427e8b81050906ce0d983c287930f241f1808f018513d63e387bd066d125e27a813686730ce419d43cf89aa125a123c059048d0e5e3048240807b2b6c1e788af02fe0e5c01e46218536079c14844ab951a12aa2f0c8510c4112ae46a89af095503664dd818b0bc20362044cad30416022409b41d783ae2b5a2aac55515c511be09a85df08dd199e0c38ce903dd170646885c08937060424d405780ae2b6a2edc7610ce1036606c866688b30cd422c40c5818a2b4a24cc71709310ca62ed8ad2817f0ca405f459589b216521bdc4fd146d0cde5308b9d14b5078e1bd8ad4809b0cdc026408183c60202243c4871ced112601c84488d1b058c273468185861f8c120467b85da29cc2e985348cf326bc1d546778716008c1c0466989e602e20d0c1a115ad0b0604982f105822b7a034c66915bd019e0348066829f053c14e45af94da16ba2f3c5e715ad19ce56f808d07a60f0403880a700a90546497899102a119c6558817a844f04cc375822682a73c2c7a181528cdf1fa40044665866a150a2b6cf1715ae15ec315455995c226bc2a044879cf2156424344258ada114c21242eb95aa177c33282ea8cdb059c56b403d807a0d5a02bcadf05e6015c335c0ab0a5519a617883d2837b011c0de4565807613c21a7c8ed11d60d3c11643cd8aca0f32333c84b030210b22c6c29b0b190f2e46883ca8cc72ca40dd45438866150a330c1ed0ec20b72287ca2315ae00e456d437f8cbe13a2081c37f02061aca261c50f0259017e02f84c30775197655988e70cb711e45d1850a8c7f2ac428a420d840a08342d3c08b04451506176854114c113ce0ef8299046d0eae51182f680db01b41ea434d95b62b7431f838f069909a6165852684a30944129826907560ecc09b41bf826e081418085a6827f115c09b813f037d032656981c708ae082c044c08901910fd60b384f305090a8e15482b300aa04c41514065811601941fa464b82c6192a1accd3b0a4235541ac4439930210e224dc2d1093517fe2ff8ae088b30cb418f84518b9a2b6a0d5cad7039600cc0d5420189aa0802223c45908a2163a21ec43d088d0c463b68a58854307b43b08222852b25c447382a0850b072c0238294835b15a42b88aee82f306d41b98d030c2209b414283111a6605e414081ac8cb3005400b80190695195e169845508f5195618283d4890b11a42428134813f0a3c04f83808ca3296c53181ed0a4d193e11c8a5a8c9b098c1f6420d871e0e54106464b8b1e0702106c26f041901561598055026d0dee1be8b7d06f511e63b6847887330acc08b824e81532b8c0a48398812b02a404a4273808e0a3a088c111022e04da04ac095075907460e88aee84df09cc13781368c9304fc0e2464788a6107a02ac08700a9191605382b28c87014c028837e8c8315440a482408c7f025405285a6836f35940db46258a5a189210ec05304390d3e37a86e9069d18f6511883d0c1518ee35e80cc818b00e421b80c48c6f019409b458d83ce1632319ce33077d188e41e86228bc712fc15b457d86a237ea1cdc57d0735053604b814d05910a2656e8e1106d618720c7c1e7051105560aa818e87972adc33483ca817f136401c80be8933178c216411b8932046c13c40f581e203d213fc66904fd07f674081fc88bb0af422e44cb8aae3872247c46b091d11c6265813683bb2b6c1948470833b06740ee42bb8c2a0aea310c9b1040106460c88276853f0a7c0b186208c63056413646259c3a186671985be8bb700e421b80c28bb31504046822483072b542f287ed03050c466998d3b062218622eac819074910a67388e84875324ac48f4269849e0ebc1d4420d841a09a4280406b803a026403543eb8e4210a40c043e19e0a052c783432f907e19441f541f187c207c20eac3e1065d064e0c9832e82ab05540ea419d82aa06721dfc5d5077d175e2ea8e5c8b7f175472d4187830e176a0dbcd7f036d042668c85d6820f041c08442d9855a0b622c4c5d915bd152e46e854a8403234c10045638b7e2b6a0b8c57b02e1148e2c48ad4890b037c24243f381c60fca230c0df08c112de0ef8562893b12fc25b40d380a60b0c06981d2874b238424e423d8a462b520cdc133033503f673783a4808b2b5407e80448103020411e43798266189204dc29906720de2018c32b00610216042809a8c5b2b5c0b084488c57058c1b4416582ca0584096403182ca00c2314cab710a6283a02dc24100b60922303c60715ad189e6b281ac87530ea415945199cc639aa07acad501ea1462312cae11446203415b445d853211721e5c9990be90e1631783ca823b2b54171838502391776142831085432abc4238999054117064b686550b810c26184858b8c6a09320c4c1890bad0fe62c585d686bf38c42ee42e794461c84391846905cd02fe21b835e817702fc05d8aee845f1434117428b87f206d41458c608c4726bc1eb4621858a0a4a0d5c1ab0266)) (q (ReplayFast.packedGroup 6 0x84e47182128253078409441938d7a03320c8c83b09f505ee5198306808333a40f7818705ea33a40f7818702f6064c0ea8d71008205ec0c9819115ae18aa020cd331a7e0d640c483f902b206d463c8c630082194c3b6863e85eb0bd40c981d5061614846b88ce903de061c6a0818907f205640da8c7918c6176a185cd331a7e0bda0c8c1911ae10b0638c861e83232b8455887550aee0a720bdcce903de061c0058ad703220f640c483f91a7e05646998c770552077c160815918f206d46318755156205ea181c32b093d0be60ac837285ef351c140868085eb351c005828107b906460058d4107b1058610580cc82870a1c04a8352819305840a181c28113022406482cb0836010c0c84085877a0212063cad3068a10ec06342dd8aba186a034c5d30cf601a409642d9865a20f42a18adc85ab023429a41af8aa606ba156c4f902920a2c16580510cc50a7e56b82f309b211c2144c2890a62183208dc12102350a36306835f0b8a0c62034c4af00d10a2e02884f90a6508ee476865a84271dc4109422187fa0fdc2c741f58a8e0aac21883cc82bf0aa416e40ed8b162b5206ec08d05a902ee546823114b102ce1e983b5016602ea06dc4fd09da183a06bc6630371026e7088add07ca0fa42f9852c80cb0cb418f83ab15b5012e2c08ada80830ab41fc815918ee01040ef8ad70581010602088d515be23b447588ef00960fe40da8c610d1e19d4341815918ee0ab43e88ad7031211ac032808d15ae10cc15684210cca037456e80cd05b200b456d8499028e020421a81f480cb01943b9809b08de2b74196854280cb2ac447588ed08d6235456f843311de0194076854280cb2e7455888d515be23bc2ac88eb11da11ac3f38add0bca267c06b809b1466244406d89bd00ca056c50b83c5065a12fc17c81df0ce503b622c8ae080cb1494338404187f2057c020806481af179434c406582b231dc0da8c6115ae0cfc162858c808301040ef83f902b231dc1568ad70581010603281df02be0fe40da8c6102b231dc15687ad0f56062456b85770afe2b8424889af15be296c219808d01da00b417b80cd15b6035c1a3804081db19ec0968221010101960c4806504760fe40da8c6102be2b6c21b84bd01d908ee1fc815918ee06d46308ad7053d03b602583f902b231dc0da8c61083e03b456b804103cd039621b831f0a91026e558849b13760d22032c15f00960fe40ac8c77036a31843498689055a077c07284b115ae01940c581450135019655882f50d261a240328a3315ba1154570845904ca1622072c28d01ca2b5c19c830b0b122b820fac57b0839057e0fa818902be2b6c009800f00960fe40ac8c77036a318433a86930d1208ec3d587b106062b7422a833106c61624570423b8312057c56d8013001e004402583f902b231dc0da8c610d261a24156828b0476118c0af8adb14462b82231cae10b1226bc20e82070afe172c2e34303896220f429184628583058c10b423b95b60cb41988add146608ec5118ae085171c7c2d8415f80960fe40da8c610d261a24268815e841f26bc17f41dd95ba1154181415f85820c940da8c61086e056463b82ad15ae07742f88ae109be26bc0af87b10afe0a2a0afc15f0aee058c2d581ed0f560afc148415f8026003c107841f0a9210740778add15be0bfc0af84408b5726bc009800f14b6110456f82070a05134619283f9036a318421b8013001e012c0ac8c77055a1344046836301ba033401c8ad689a30fe40da8c610d261a242c48ae080972abc02589af15c10b061608ae083eb0fe40ac8c7702e22b5a025c8e713320fe40da8c610d1e062426886750d262584196885310b62b5c3158577082e2b740ac8c77036a318456b804b055a058c0fa815918ee2b7422a830315c507d60fa82170c9e02043048ae081f703ec2d544d18e3a217426842f7944626bc2bf816f0af6012c56e883d0c460bdc27e8ae3009214ca353c6bb13260df2352c1df04ae0922351c015003a02e22f3c5e7062514764df85550a3a099a350c7cf0faa2bc21f3c677026d053e0a7848687cb0f941f385c51c3909b60da826c8d33267c3594533829214ca320cab70c81176668186108b3f2354249422194e2088456f812f040d0f2604682250bb2167a13ccadf04f210e41e445cb83ee150a041c0830761147e2aa88ef0a3e172a163c08f058d187e519861e8d03354c6b44641908e0eaa30ec32d0ac5161656e8e0f06a21872079c0f315c1089e0998585044d17360c084690b9916966998281033d05e667d8ad719d205e22ccc76d14c1140e17685d307a5114602983a084b32ac4176859904b2140a1d0cad503a60df404e868081e704cc0798ba30741071602381cb038908ce02982328483052432082410aaa296210ac14900a61a6410a860e86072b7418185a4867b0cb4192833d08a117a655885cc8ae7151c2b94129828604a22e1c5c30bd11a7e73b83fb1cf1173e4df84b90b9d186e56e820509f209cc24b45fd803e006c56b813108ae17f21c2c61b07090de62fe81cb15ad08a6112822905da0de22f4c5e915b501963d687b106e9017e56f8adb085e14ac56b820301562b7c032805f026e061401182ff0e3209da34ec4bf08bd09ae1c7826a86ab12fc28783548d3711a433c438995aa1aec4c883888d33014c27e873703711a5e02981e288fb) (ReplayFast.packedGroup 6 0xd8c69984d7030e33ec027835903aa34ec1f2837315c207740be8ab1135e0fd419b8a711c9e098c1768ad30376351c6a7828115b62b5463b81730a0e107c3138e0305622b5c31581cf09e60aec2b88569012e067c3068e5702c63a3478b8ae31de2168c2738285039a074430b836c833f37e40ec8ce9033d0fd612b8ae102fa2ac456d89af1446139411c87bd05490fc61f683f48097012c56d42619dca098420381b11de20fc224acadd1e0a141426984890cae19da0ddcadb15be25fc46a8227101a29c40dd849482fb15ec0be4495944611042b78773121611a42e1848482a71dd40a9417d95ae05f21b6cedd09690ce67278edd079e395c145ce6300062ac212bc41d15ad08c65d18a5e82ef02140bb828a800739ac26f839b06e215e42de840d00061252113cadf14e20db205dc9af04622a343f6863901761be42f5879715be095c11341c5838a12f2074ce4f1c060ac470c84df01d20ce20eecad703b910ee4d9843a8923058c24844e58e46212c508439b8a320e6a26fce6306bd131602485328973088c1e0864507a505f614c817c880328ac262432f95ae077c14c83790b710366558832f0ca617540c5823905fe036430a852283bb15dc31541c38396070a023c047072a07720a9c77302a50fbe19a857b04c906fe0df8adc8317194c39181810472062a12dcd330bba12e20a9ce6306ce096c1af848d1cd63a340a943cd86ce3bc407ece8d06d60f341f78371080203f226bc1870619017602e81368427014c04f40bb91aa084c05d40fd8362055473180fc89a331842688ad289ab0afc0ef801b003a156c593824a82e731840b98ad2826b12c41d2813489a32b5463b85070bcd12e614081b6896b2ac425c44298852395a0c5c61508e902ee0c580ba880f3bc4206415386e215e40a942fd95c63bc417e840682a716f42b08152895f0a1c24e41539e1e3b9477c815288bb12bc56b816308b90fc677c81551e220fc20a9c3d902a512460e582c5092106be2298571035d0ff626583fc88530a241e740e986e2395c200860d036211c40748155029e03f21face6b085207f40ed83f4892b06c424a440384ba0552027c403009d0c5e78b831687ef0f341fb81f687fb18cc1c183f786a2159a18dc31b07ee0ff457740039de22b8c7878f111e0a3c1c2538ef9096a000a257c4af15c112f622b8649026d0ce6731833889730fbc21481db0971101e2008406892b0fc40aa4403892a176207ec0fd04b90fee7078add07d215f41b941d19cee39e4243840307f6074219cc35f1cd60dc419c84b9880215e4203c1b10b7a055478783f087eb10042de81b11e1e06741f8c31704b907ce74081f284c3098477f43d98a72101a1cdce711d0d0d7e73783f0867339bc743430d861a0f62005c00b07b106c67a181b084bb3d0c12e42c987ea0b22034c2ed14e201a2193c5550ba109662aa851104b108be006822e85730c9c1cd42a786be2b5a0fac0e30671043e26b81f4818f031c237400783920a9c15c810f000d090e04e8242895f2b5c0fc829c893f098c1f74233813a08ca1e7cadb1bf20f3a0e1c043038500263f28008893b2b6c21786948933215c30743cf9c061612152c9b1054907de1e681f7079d125e38c8a330c1d1246021827688df383c56e84cb08dd0b2614284fd093a283c1ba861c80e7081403981368513381470c828881e3007c00e809681d303a407882c888e3005400b809688df18642be82b0853b1d8414e43c7878e2b6a107cab1041d0b0e16180d688d7014c27e873701ad096e55b85c0800f096c003428d851a395a14ecab10539118e3de87c3141d0a4e15e829288bf20f42f441918cbe2acc0c840c78996031a158ce0305610f7669d83dc85630e8c15843d586d618921e8c2b30a4d01ae00a806a877f20e41df439b89b210bc29f419191ce06421a2c07d07a9091e4df84b9097e0bfa0dac1b515c5032e336828a8007000c77240c78c3213941e8403b95a60d1406580c700760e6a025c46900950186030824688771c8450840738396011c039419192e20642215ce0503b109ae1358ada877f200c215424b8bda092a1b0cad702ce136422f42fb845a196a164c2c906c22b6c1b58adc812f025c17d854e875f23ac28543838c6607dc1df438199d2013a075c0eb07010aee12985a6856318641e881f78b8a38620eec18d16a20e0a022cad508aa01120ddcadf11c60aea0dac4fd14660b2c0a4804301ad042656d85950a7502be56984330561004e56e8013002207dc0ee404f836a1844084859d04d9008e0278023075e0b340dd40a1815e02841d6443195aa030c06686530d7a09ea001c55f00063a020b9cad518ee141c0b94421865a211c211441f8c0a12540eb441d82c611721d4c62f0751106e1568ad687f309b430243c7901a25a41e343e59a8e0a041eecd4f036d0806100813482b3056430881090b3a18c21e8ce350b7d0f3e71a85d6877f38d41df43cd9c66175a1e2c55707c90e8e2ab8e1e86e714b41f243138cce34fa005c6670015061e0c38d3e861b061c00541d783ae0c4a0dac1b506190d8e0da837282b30564186435f82c60e8a1aac49715b90cfe2dd83d08673039c1e743318b2211ba16cc84705b10cae3538ad480cb0cd403242278dd6089a18cc01b0d450c2e5118354860f29c428142f588aa135213dc27b15a9)))) (q (q (ReplayFast.packedGroup 6 0x641ca803700e61af423e873706ea0422009cad50fce194c38c89af092e19bc10785e5133e214442b8a1d03a608e42d7833680132b543298719135e2a343b6865b0cba060c1d78639053216842118add09020b4c09e828305d602ea001cae30006004c00281c515c2075c001819115ae2b4c02f82c508be083c08e80c90012383c6fd8d3318c20d8c67d804f1a7633a413681cf0bba0a046a381390c4e380c70c818706b2096c26b81f107f604ac2da84bf135e3c5c2178ef115c6058c0da85fd0c56185c09b8097090e15a42b882f30c1a07dc02b88d514e211042f086510f821dd43b9823904a20b441a9821507fd015e7278e571dba12d47468419082e015a009cadd002605da064c085085e010c0e5869d0192059428682f1030904760e28ae10322075c56b805f08be083c25f8003135e0014546876d095616842a0811d010a05ce56b842f0bfa0a640ef862b017215a42b882f300ae14ac28682210c0d04762488ae280bf31841b181c51a66061c67d804f06b234ec570819103ae33a41368ad7039e096c26b81f100120fec2ee800315c60014390872305f6351c14081390c4e04ac0b98003038a2b840c881d715ae05a457187210e460bec0a482cb03860014569811d09c20b2c3908723045a2b5c0b489af036a17f414c81df0f7a18ac09b85970832105c179805f052105ce7468ad702d21c8439182fb02920b2c0e1822d1c1e26bc78b842f036a17f40ef87bd0c56121c04b824b0482296422085690ae209a4727825504a211bc0cb8e570c1a38647018dfb0b460704299864b0442111c06783b680132b5c00182ad15c5000e0e28d3318c20d8c67d804f1a76061c1ac81d71e2e135c57081911de22b8c0028ad315aa31dc0b9850700062b747078ad719d205e40e7825b03e20fec09584cb0012351c0a485a51c0a0a240c5817d08be0af40d3820f1442287456b8ad5133e26bc473862910a609fc517846b12ce08f40ec41a79d1a37ec0fb85fd03be121c0d388d51c9e395c76e81d4834f065c72b8e591c9e09d40e8856e832f137c1cd80e90ac2398c735417d8322075c3908723045a2b840018add15ae05a40c58ad300122b544cf8653135e00142178ae3057a077c3dc87bd02fa18ac1208a590b2e11040e685690ae202741e8852704f60bcc110824f04a21af41dd840f076d062e5698ae103222b7456b8009000a062c56b81cb15a62b545718add133e064457089af02d21c84391822d02f9062e10781630d3905f615e81df0f721ef413b82330481002656a8653135e1db411d87e30c720ebc00485ef066e0e240c086b914ce146c107409f8bc2062a001cad315aa141c0e28c7718c205e41b18d33030e33ec027835909ae34ec0b98ad7039e096c0f883c519d22b8c27c81910ca62b840eb89af1e2e00142178ef102c617f400184f9063e2a343b6865b0cba1f8c31c85a10916052424082d304fa190c06b40039a8e05242d282bd0d1a18ac1428e0501ae06bc0e48569090e0e8c1c180531dba000c0c881c50c5615a40e481cd15c613e415e81af03be0a645698ad50ca600142178ae10f7213d423e82ed14e21af405c830105e608840d383bb095a103c28b400380062b5c18f845f041e0dbc24e84bf065e065c29d400389c6398c0fb809f07da123472781db1cae39ac00181fd02fa3a34191811d0a6d075e0eb8ad683b32bc4115859283af059c2bd836883ab07dc473856d1d1a0a2a0e2cae1053a06420ddc8eb136e099a0dac01509a9069e179831a833f13e40d3413d8fda23bc11684230bbe0cca04fc8d515c229c457183df135e124c15e81df0292016c56a8ad30d4a0e141f0813d000a0c7c1b38ef1079a0a54236861b0a6e104c72c809e83232b5c20e417d84c20bf434f81f2807f2b5c0b18379025e04b401f822e82572b7470783fc824b04ac092837a827333ec09c415198c22b4c56a8c770a0e075a09cc1cf07f104760c8829515ba0ab456a400583be0012076c23114b1027e73183f0800b00140ee8257053a2b82002c25702fa2b6c5698ae1135e00143208ad703220a5456e8ad5055a2b8a002cae103ba095c0be8ab1135e2b6c51184e5000a19e44228239066e2b4c38c825f15c60cb415a80d915ba11540dd8ad705da0aec56e816300a20b140a4809f0389036653389af15621c641ba8a31145a288c2728679108a08e456a86530fce14542d780f50d4211f44c881510e6a11ec076848f02721ba434d400595c205f412b80d903ba2b6c511800515ba083c3908ab1135e139417d40e98af2047206ccadb000a2b741a88e0f1bf231841b18d3309ae061c67d804f06b207541f48d3b02fa077457089af04ae2ac456b81cf19d209b412d85b50c661774511820f02d21c8431e84fd1de22b8c74684e51e2e351c14081490c0a189c06c82cb036a398c187824b077e08b400e82390882185c76e80e881b337e470785b502fa0774570825715a6036456a411d83fe047206cc3cf15ba0fdc56d8ef114463c5c06c8338823b3b74130400583ba095c0cf876d15b605f457089af1562288c2728ad3075e08ec32d81bb0c2606041a784fd08be11640028051058a2b5c06b814915c500163b68ab1151a150456b829902c600141648668800b2b543f18653000a0b8c08e82f50425074607883d0833f067c56b82ad15c5067e12b8df918c2) (q (ReplayFast.packedGroup 6 0xbb42e981df00e100d608986850181005621b8019002e005401a82d7011a2b7a01ac4e10069038e07180e70639008e1d9802281eb10dc07a40a78ba6029a0a2c5510ae904f614d80cc824f077c22641079562041a009c11b0025047e557831481e702442b5405b83d20ec202bc05b00ad02de04884f2816b117400140a98a7605cc1ad406f856e04840cd402785360234048806f0866033429d8365016a02dc01385450359024622e80028117117400140498e462ac457089af00922b8451187230e422ac404f8ad5023627fc0458ae10e461c84558811b01d2052c11c408b95be10cc046808b10321182045c2390b2206042608597028a155410f812f086a022c0a2843315aa267c31a8ae308ee053c09e86968117022c2aa83050965022e4cf863508ea02a448f811f0116081c0a7804d0439022e57083d30116024c07940498c4611cc01683bf047100b65718149145e13f44d78ab1013e046c2208a5914b62b7c2aa82ed024e174c536821f025e2b7c219872115aa0efc4cf85910302051431a809108660aa4103802d009102461e9809108660aa40168048812304b404883448093119c02482c3086101860438061019901ee03d812c82eb000c50c8a0f02d2068a0b9c0930bc5058601c816082a702340a9415980e218da0abc1bf002a0064174414b936e20640fa40f3829603ca0aac1bb12420bb40d940f181e211c41254153855204c4330844b043d05460f6876d0281053e0ba84c68187033435e80c2827f10cc09ec02d0552023431d846680ab12dc001401b802a006c00e8054820f26bc083413982c62b5a09acae101b2083a095c57f1562161a053c59b014e0c1a05ecadf0a8a089405e83c0823b0a6c10b4011801a00440c7408b95be022c20283c08237000c0fc8ad6812f0ac430c80970c4d0426329824c80bb0a6c0c980c2804f11740468433053614ec066802700b901260298049047a0cac5784107951a0c42021c2811a8e34cc17c818705ee010a03aca8d0b3101be0378074813f1174001400b88ba34cc189800b03e206241ac404382b20f72009c54d081a004c021809e8203007400c8edd0c2e00da07ac43d086603d456f40fd820210fc06640f595c22b6c406811a81d3144c22040d995ae0aa425f850f0341035e00182a915c604fc0d184cc81932ac422040c5818a14bc1bb40bb897e143c1b284f106ae2b5c05d81a0818f2b5c577858f09b603da05dc13106ed02e604682af0a8e0892056c0c70b8a186202fc64d00bd027e0ce857f02a9016e301805b0be61802021c25d013e010a051c0ad07cd027e76e84a280170c4c005409781e211c4138408594460b9c50b405f891a0dc42bc803680b710ac14640378b7a0f6401b40579c1e10a201bc013006e100a027c443055615ca021cf11062d00de787831680273c5c0d8400984c60d7a002c9af04b1000e0018ad702c60a642bb81eb0525000e0c88ab10006004c56b400395c2000c56f819111aa2b4c5718037088215bc5448a83000a29c446a89af092600240a4400595ae2b4c0e28ae1000600dc56a8adf11aa15bc0c884410ee61dd40028adf11aa25fc113890b026900165388e630b823a3423c8d471a6631841c08d3b1a9e0a041b38e4d000a15847358e5706ba1344313400595a606440e28ae100062b7c53888d5006e11043b987751cc60d9c726847918c20d8c699818705ee2b541c08d3b07ca135c0f8809b04c60fb40028add06d638442e08e8d1bf6010c001803715be23540e28ae103221c6400289af068e2b4c2208ad51c9a2b741b58e1114e211e463083631a66061c17b83811a760f946fd85b50c32135c0f8809b04c6351c6a786530fce03d41408ef115c61364275857b09a2133c76e8627092a0d7472b8152808716d478b8619091a03a201bcad700062b7c46a8ae1088206444d787750ee61c6401b8171069100de571800315be2354570844103da29c40c88479135e124c38c8005068e2b7422a814105b9004e571819115c2000c56f88d500260ab456e82cb029229c40028ad3135e11042b785e1092607b43ba8773030208e429482d101b6035c0298043085a0ffc0bf83d1012a028c1438247020e2d3c0a14013800606445708adf11aa196c5698ae3029229c400289af088215bc24981ed15122a0c0048add09f20c7c0a4868d057a18ac0e581cd038e092402d81af0ad2093c227835480131dcc3ba81ed135e2b543298a710bc2267c04f82d1093608e407c823d07421aec33e867f0a36055c2008a1a80072b5c004819103ae000c38c8005038a2b844d7834715c6004c56e8455006e2b7422a865909aa13cc102813706aa168c24e40378916196a009c0090322075c0018719000a071457089af068e2b8c0bd84971466083c42888570b2a08e419b82ed14e2271c00982db05f5004e042800515c20a6427981df0292058c315869d0ad215c405c8173093a147c128824480132b5c569819115aa194c00187e701ea075c0e28ae1135e1c64002834700262b7401b814f09a62b8c1b58c6106c634cc0c3838106b2135c69d842f00120f940f8809b1c22013c6fd85b50c66351c6a782811e2e3bc414c84f303be0af43158edd00ae239c209861b04a60c64176865080af03f41ae862719d20542027cad50e3226bc15280d9096208e419b403795aa00145698015002e) (ReplayFast.packedGroup 6 0x15c42438027091a15e4080400b883a000c04582a915be2b6c222808d03be02f40b1811b02562b844d7801115ba00d401c813d0016000c0468adb088a04f409589af0e32125c00f834700320b9425f82350039002e09385690ae2009c179800b014e0ed419683370442118c57184fd0d19009e0888235018d007601380f68027000c1548039019900460018adf15b600e404684450552033456f800315b600e40458035023600ac00a8445002609ac00881df15c2058c0888235009e015c229801d084604bc1dc812d0099015e56d8445007209ac04582a901ba00dc2b1853b056602e4280401d81a2000c15481a309de16e4102801d0042007c147404f95b6022c0278003088a00e413582350222005415484a100ae14ec06e803680572b7c0018adb088a00e4009826b0022077c01a816301160aa40468291027a0cec2b880770ad200ac56f808d15b6111417883b9024602ca015c0570a76136c0158111035900ae046854505aa03cc096802b04dd015e28085450419004e18f8ada8023058c001811b03be2b7c01a8057002a004456d803915be022c04684450552033418f83bd00b609ac05e8059026e045c009405781160aa456f808d15b6111401c831f077a09ac04180bd0846033402c80b108a6081409b853b022a00de26d85fa806b02dc56f401f8e32083a00ec4ff01aa06f200cc00315b61114179826b0616083c56e401595b60dfc0024013811a2b6c01c8445027a158c08a84db0359002e56d8adf05e619ac24e400595c22b5c00c88e7002a2b74001800500aa002c045803515b600e421b831f135e2b8c55b808d003a158c1ca84bf09b61374018885d10b608e400980cd00420e642298218803b005456e800300aa00140058adb063e10dc0458035135e2adc47382b30026022c159808d15b600e455b81ed054203741e485b901720bb409980a907260e4416683d08033000c00a8055000a002c56d8039086e2b7418f89af156e2b7c08f87730eea160c00c839506ae12fc0184019800a2b7c55b811f03da239c2b782bd07a1004e046844b03be088a005cadd00062adc3238723135e190456b87210436041c57182ad013e33a463b80430016026c7788e111dba26bc320809f108e2adc67486470e421c8c10d810715ae0ab463b80431a6606246a3847f0502073c67d86310c0a189c2658ad507ae0f8c14a83cb18c62b7c7278153015a046424385a5093e015c731839b1cd6076c0fe8037094e053400984e91bf1001600a8add15c226bc55b8ae315ae13e402a8003006a00643238641058e1c8439182ad0436052456a800508161054053814507960282002c01515ba2b5c571805515c226bc01a80190c820ab456a8149156e191c39087230436288c00182c700d213e40028add06020e3c16785ad0651001600e80ab014a0e7414383c7000a2b7c21983c2803b26bc56e8ae30602000c1c582cf081210442fa80a7028a028200cc01515ba2b844d78ab715c62b5c03484f9003a007c00c805500062b6c18f8437071e00e40df8355093a080c1b2841115be024c25f88e7014e15bc08f8279142204843d9810c80d326bc55b832d10ba216c42389570c9e2b6c538838f093a2b7a01ac29b000500c650883e30c15009656b82a90262071c0d481690269004e25486011cd607f40808013023207cc2d285f680472b5c154812f02d9005657080350eda0a046a380b51a661dd40f68853132a2adc4738961084e000c0448adb1bf6010456b8ce900aa0aa401c81ef0582061c67d818915c63bc417b8149039e11fc0db8373002a2adc4298ad7006a0224473876d0eea1dcc05a81ed132a258400180230832049a00acad518f20ab4165801501f618c40128e631c1e18142da8627012e12a400480bb00062b5c154803901f62adc02a82c10062214c5718149135e239c1928415010214340b2846500d204bc31680d70a3a173c0ba834107d613f42958adf0ce60f6c05040bb81760aa401c80fb1dba023411b82d7090e03c4246860103b639ac0fe810081772b7c27083eb0176083a012ce4d1c9e1384057402390a62b5c02a8ae3156e05240018adb007226bc21388e7132a008c1b284bf041e133439183eb03020cfc56f881901260234257855502a9008e4298ad700aa2b8c55b82c10292000c56d8039055226bc21388e7004a152c3488adf093608dc06e80df10320fcc2f88203061613742668023054604dc0028060804b000c56d8ad700720aa44d788e708b6030439183eb03020cfc56f80010126023411b82030986009409785b68183000c56d8ad700720154154820f026a12fc09880c506ad02264738ab70eea1dcc00184830b9a12da01ac853132a2adc473896100062b8c0608ae1135e0a742208a5b15be0bb42e9803515ae097c4b8842710a62adc02a821f08ce191c097820700920654044403595c2214c55b800311ce26bc52d85d3132a258417680ed0aaa110456f865b053a0304571829b084e2b6c56b8055043e052407386850d160af41cb809d070e00d455b80550582214c57189950e421c8c0b4833f01b6271426640db95b600e40dc81c100a606641be814302c100d6107803502c61a7201acae302922b6c01c829b0c1e083c06d82bd08d612fc1cb8143013a04dc01a809906f9039e2748ade8183000c14d8ae111ce2adc4d7829d14b6))) (q (q (ReplayFast.packedGroup 6 0x1456d800700022ac44d78a2314e220342ff84e5006a23543ba877300660214100869b00de04940fd86f0800f12dc0014005800610cc570804d000a0b8417881e1040e0c1c0f6841d156226bc01a40058006027c046841d02be003c102800d0006001404f82a901ba043c2198335009a08141c88393000e13bc577812f040e1092007c00300720134154800f02ce0ae405f802306c20a7c103807a801f000c04f808d02be0c7c20e800d15c6003c001841d15c613e457089af00022ac40068433063e004401c801f041e05a43908723050a012409b8775040209aa007c61b089e114c001809f083a2b840078ae3029226bc0008ab114e2167c1a1800d08660c7c00882a901ba00e402b8037101a16cc0d04007800e000a00ac0291562235400a8ae315c226bc01687750ee6006c1f58349083500a656f8001000a11541f7401b80062b8c55888d5005a26bc538814502a21dcc3ba800d08aa2b5c15687190d36019456d843702ae081401585a8802b2b8419a88d5156201144d78a71005a00bc57187750ee613ac06587e700a200ec00a801b060a067a00dc00315b610dc25d871911aa2ac40178555005a1dcc3ba81ed15c6010453889af003617944cf8a330bc20b442c8803d007d006e0018adb028200a4027401580060114558833511aa00b43ba877315c6032c4d78a7100a20104017855503da0504275845504be11a40258015060a0c041d2848504160cc42588564802b0054035801a80972ac446a802d0eea1dcc2348a71135e016201dc00500062354017845504ca1524072843905be2b6c0258589121e242c4848a2308d2121408280f9011e1a1c0818053007501460028003066a13242a480e515b611a402c4045808a2b5c0b88ad4808b00340008ae115aa2b8c46a8a71156200b44d7859f02a20114032841a808b000c5718045026e0c0456a845500a213e40a482870719016e74680058006001415e8139034900ae015800280b3000c5708a2301e901560078ae080a70a6c001400580aa0012027c65906960acc04c82bf0411004e08d8012801f046c0074049823603a2020c11b0cb500fe08d864e806b046c19b40338236099a017c11b0add00b608d8440805712fc287835680532b6c56e83210699009e56e8e1100432b6c6fd83d4803b00e408980728023288c008400b894a002c1d4401b874e01b4051838a80331c8c24c401581de03aa002c00515c1004e0008e6306ce017a002c11b000900460018039097e03642fc8356800b000400287c1023d00360068ad6801f000455889af14e201d2006c0010006003408d88d501220aa400780c915c1003e0018087000207b41298ae1135e08a2006c11b15c6003456d8003055210dc01c800111aa2b8406481ed15620bb44d7859f08f2000c030400d8006022c154801b00022b840f681e511aa0322005c5550ca900060008ad680132b741ca82728003046c0008ab108390006570800b0012000c56f808d0866166c17682a90122000401980a703be0562004c009135e0cdc009841c8003058c0018adf011a10cc09e80af15c226bc048800d0552002c004800107560cb416c883d108a212c2108ad505a6017405b800f01c2051c0ad801109fa0bb4183859b03be12e42e48021031a01f429e807902ba02740848620802300040048ae1144626bc1d588450021003e56a89af07562114184869a8003000c56f843315c20024046800b0032000c56f808d086604f40048ae101220034154800b00c600540018adf011a10cc09e806315c226bc0048a2300160004007801d00062b7c0058ae1135e10cc0048a230c460bfc27e8ae3004e029c22b868c804f13d420e401d816e004418380630b922b7456f82ef00fa04dc010818d09f22b8a00ac1e7002a0bb433d80a700e2088c0968457026e01e401082bd005d00662cd8015935e0cdc20e8013935e288c27287bd054a08e2008c337083a139411c400f867a01fc18384f50839003657089af0012288c007813b001a000c0b2804d15ba20f431182ff0cf213f4571841d087608b4262804880172b7c570800b03da004400489af1446004c27282390f7a0a5a009cadf042205ac0b782068023000c2bf8ab1025614240b7820680172b840048adf001615fc315400b91de02444d78a2300060ef41dc841d001605940268ae315ba168c41e862308e6007c10784c50059002e1dc88ef0006081c17082d50b2e15fc558850880132b8408d800b00222b740b1800315be023456d8445077a0ee4004841d03da23bc00182a900722ac4083851f15c62cd40f082e1029214342618013060600a456a8053133e194c06181e301a6090a004cadf0016058c08d801115ba23bc001808b0552023456d84450072002408e830301fa0334083820701fe19ec09784490252037416581a3006e14740338ae3003e13dc06785328013058c001811b02562b7c005801115ba23bc1dc83bd135e0aa40468adb15aa267c20e8009065a215c428864f047219ec28f820709862b8c014813f0ca6052422840099bf60044707811b15ba2b7c56d808b02c6002c477841d19d231dc08380430b6a000c0208373055203746a380090006005420b833a80133a3476e812b1cc60ee41de81cf006a023469984451c9e125c0c48cfb1de218c423f8605012e00241b88003007204f4093803f0ad2) (ReplayFast.packedGroup 4 0x34004823e804300540138020806b002c57180070b462b82019c16915ad00061d2800080631c8c003401d803a2b5a017c023075900b60a48ae28057288c57040298e42001a009c01315ad008e00a802700462b8a013cab1000d0036005800d000d008e00080090b3d0086004803f000d007e57080010bc2001200ec0390005006e46a8000802f00044068ae0802b26bc57040138552000a008c4370005003e003800115c22ac411c8048801712dc001400995c229c4000c003096e0002003cad70839001656e8ad7013e107400a8c7705f234cc0c3830d000e33a402a8ae100860bdc0f88004800f12dc001400580061074006800514462b6c21b831f00210016001805b135e001456f8a71083a2ac401a87c103da2b8c2cf8ef1001a393400384e50e462b6c6fd8459041e284421b8373004e042c76e800f002e185c0094007883a26bc558800515be29c401a8239100a038c04d805b000a2b7c4d7841d156229c401a8239100a038c70888d500662b8c27c81491de2003472680451dba0e7c00389af14e223540198ab1006a1dcc3ba800d090a11a41828031064d001e56d8021063e001c0098f050c2e0f84244800905a6002a007c00315b62b8c27c8149083a081430d820305a6025400e83a0800f13e40a48047064d001604f841d15c2)) (q (ReplayFast.packedGroup 2 0xdc002400d801a00d4002400d805a00ba005c03b0009001e00b8005805a2b6c008801d004a007c0038005006213f401c84bf001a008c0a1400780360082002c00b004e00145708019000d0096005800700060014012403b80162b84003800508bd00e6005800515c2083c003400d801a0a9c0014037802a) (ReplayFast.packedGroup 1 0xc182800700020012003c0070062002a003c00f0052002a001c00d0022000c01580048007000c019800a8007001c0098015001206ac0014011800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80840008000000000100000000000000000100840000008a0800004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80840008000000000100000000000000000100840000008a0800004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80840008000000000100000000000000000100840000008a0800004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 47, 53, 55, 59, 86, 91, 100, 172, 215, 230, 235, 243] 0x80840008000000000100000000000000000100840000008a0800004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
