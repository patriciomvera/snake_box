import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16a2744c895) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe618c29833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023f478881)) (.fork (leaf 0x1111a7) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a473869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x12622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c2b847)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x202304588a1)) (.fork (leaf 0x1ca1d436865) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x13e2744d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x106a0b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac3282d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e27c4788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822e45b899) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe619c31823) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ce394718a3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466891)) (.fork (leaf 0xfa1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x73066)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a23346288d)) (.fork (leaf 0xde1b43584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10e1ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15626c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x17e2dc53837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1a228448889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac32863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x87)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432849) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e2844f81f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622b454831) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x10e1a1) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x12223c46889) (leaf 0x115623444))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1ba354668c5)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1ca1b434865) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b22644b889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1cc33857) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2744888d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422744a81d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c69857)) (.fork (leaf 0x1021f42e83d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625c49883) (leaf 0x138840))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb355f2bc)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x2023c460881)) (.fork (leaf 0x1722a453889) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x18624c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d432825) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2744d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1aa34c62855)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xda1ac2682d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10f1f5)) (.fork (leaf 0x1c22844e891) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x11018f) (leaf 0x114621440))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1b432863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x114197) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x610a212422843084)) (.fork (leaf 0x1131ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1da3446688d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12689c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43d85d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x15a29416825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de33c6388f)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16625449883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xb155b2b4)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac33863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c2344668c9)) (.fork (leaf 0xea1cc32855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b633c6584b)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da394668ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c64859)) (.fork (leaf 0x13623445883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xea1cc32863)) (.fork (leaf 0x1722dc53837) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17627c4d893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3646a855)) (.fork (leaf 0xf61cc3585b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622b448831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15629c51883) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224446889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd219422825) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea39462865)) (.fork (leaf 0x1722844c889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x10f1d3)) (.fork (leaf 0xfe1dc33857) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x18620c21803)) (.fork (leaf 0x15a2944682d) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21b43584d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4c821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be36c6985b)) (.fork (leaf 0x19a2b44680d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc5a899) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b235c4b857)) (.fork (leaf 0x2022043f861) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20230440841)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb5563234)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023e470881)) (.fork (leaf 0x15229c52889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d234464889)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x18622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a631461883)) (.fork (leaf 0x1ca1b432845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4e89b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021e43b869) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1422744c821) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f636c6585b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe61ac31823) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1111e3)) (.fork (leaf 0x110197) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x79072)) (.fork (leaf 0x10f1ab) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61bc35863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1c23646a859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x14227c1081f)) (.fork (leaf 0x1101b1) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be33c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746a89d)) (.fork (leaf 0x12e25449883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1d239c728e3)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d439865) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21e434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e25c4781f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c23646b859)) (.fork (leaf 0x1922a444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ca334628c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1762744d81b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822c456831) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224447889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1be35c678c7)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xea1a432825) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1722644a889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc2b837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12620c09803)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63746d85b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce33c63847)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be3646b857)) (.fork (leaf 0x1021fc3d86f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762dc59893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb4561234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619431843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be35c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x85)) (.fork (leaf 0x1622a452889) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b235c6a899)) (.fork (leaf 0x15224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xca58d240))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea35469855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be344678c7)) (.fork (leaf 0xda1942682d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x11318f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca19431825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea39471865)) (.fork (leaf 0x1422644b889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b45582d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x114a27)) (.fork (leaf 0x14227c4e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422744d895) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f43a85d) (leaf 0x131832))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xde19c17827)) (.fork (leaf 0x16e2d459833) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021c436831) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ba3546685d)) (.fork (leaf 0x13625c49883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb255d2b8)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2d45683d)) (.fork (leaf 0xd619c31823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d439855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x1762b45588b) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a32c6288d)) (.fork (leaf 0x107169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3345686d)) (.fork (leaf 0x17e27c4781f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23646b859)) (.fork (leaf 0x13623c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2dc59897) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a32462845)) (.fork (leaf 0x1ce1bc33847) (leaf 0xce595242))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea35462855)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x112a23)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1be36c678cb)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023045f8a1)) (.fork (leaf 0xea1b432845) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b22e44c889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1322240c809)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e2444788b) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ae34c63897)) (.fork (leaf 0x2022043c871) (leaf 0x132834))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1942a845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xee1cc29833) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc78881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619c32863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e478881)) (.fork (leaf 0x1171a7) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b234464889)) (.fork (leaf 0xf21a433829) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d239c64869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c4b857)) (.fork (leaf 0x14622c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda19422825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235469855)) (.fork (leaf 0x1021e43b875) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1da1b435865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x17a2d4568a5)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe61ac31843) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x10d197) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x7506a)) (.fork (leaf 0x3543a85d0ae1582ac5102a) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da374688cd)) (.fork (leaf 0xf61b43584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c23646a899)) (.fork (leaf 0x1962ac45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce19c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17627c4d81b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf61ac2d83b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1422741081d)) (.fork (leaf 0x10e1b1) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c6b8d3)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 117, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619431843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x4e01c)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c23646b899)) (.fork (leaf 0x19226444809) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2e45b897) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1ec3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1101a1) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x14224447889) (leaf 0x13683c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da394668c5)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xea1a432845) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1422644a889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11620c05803)) (.fork (leaf 0x15a2ac5282d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3346284d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19a2b44888d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1422744681d) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762dc598a3) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1d439833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1141fb)) (.fork (leaf 0x16a2b452825) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16626c49883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11a804)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac32863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x109151) (leaf 0x5)) (.fork (leaf 0x1d22a453889) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x19e334658c3)) (.fork (leaf 0xe21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x17e2844f897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb215c2a853)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca19422825) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea35469895)) (.fork (leaf 0x1021e434859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227448821) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x11218f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca19431845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45588d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10d1ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2744688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c437869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625449883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xb1d5c2b6)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xd619c31843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5a034)) (.fork (leaf 0x1762b4558a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba334658c5)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23646b899)) (.fork (leaf 0x15623445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2e45b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61cc3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e22c456831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1662ac51883) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba36c668cb)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x118a2f)) (.fork (leaf 0x1ca1a432825) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ca31452865)) (.fork (leaf 0x1b22844c889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1111d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45282d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f891) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ee35c698c7)) (.fork (leaf 0x2022043e861) (leaf 0x107607262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba15426845)) (.fork (leaf 0x1111b3) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xee1cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45d89d)) (.fork (leaf 0xce19431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e460881)) (.fork (leaf 0x1622a453889) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14227c4d897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x14624c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c631461883)) (.fork (leaf 0x1ca1d432845) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa34c62895)) (.fork (leaf 0x1021e43a869) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x10d18f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c61cc35863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da394718a5)) (.fork (leaf 0x111197) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1121ab) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3446684d)) (.fork (leaf 0xf61bc3584b) (leaf 0x12681c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xda19416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23746689d)) (.fork (leaf 0x13625449883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45a89d)) (.fork (leaf 0x1c61cc32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023846f8d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1d439855) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5602c)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2fc4f897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x11e23445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2e45b837) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ca354628c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b62744d81b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462895)) (.fork (leaf 0xfe1ec3583b) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c456891) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3446784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1de39c678c7)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ca1d434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da39452865)) (.fork (leaf 0x1b22644a889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x1ee1dc39857) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14620c11803)) (.fork (leaf 0x1da2b45582d) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21b435865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19a2744680d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19231c62889)) (.fork (leaf 0xd219c32829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c72869)) (.fork (leaf 0x13a2544681d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b235c63897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc59833) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16a2644a893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xb4d62234)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xd619431823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x10e195) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7)) (.fork (leaf 0x1722a452889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21c434865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4781f) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c6a859)) (.fork (leaf 0x19224444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4568a9) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x11718f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xea1b434865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1722644b889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39857) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1181ef)) (.fork (leaf 0x14227c4e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744d88d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021f43685d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1622b41882d)) (.fork (leaf 0x1762d4598a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16625c49883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xb2d5e2ba)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe619c31843) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b817) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234466891)) (.fork (leaf 0xf21d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6a054)) (.fork (leaf 0x3543a85d0ae1582ac4502a) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x109147) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b235c4c859)) (.fork (leaf 0x15623c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023c440871)) (.fork (leaf 0x16e2cc53897) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xced96242))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16228448889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10615d) (leaf 0x1b235c6a8d3)) (leaf 0x1f62f45d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 85 [86, 87, 93, 69, 117, 21] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023045c8a1)) (.fork (leaf 0xea1b432825) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b2354698c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c69857)) (.fork (leaf 0x2022043c861) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d452895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x139842))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xb6d66234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fc589433193120eea197c32f066209e21ddc98d050d0ede3418b1287630ae413c43a9825a04bc13f43a38a6a140a1d0c32b065209e218dc51d0f090c5e18d831704f10c7e190831f04f10e6e7d88fc085cf0b9c705439785ce38221c9c2e71c0d0e461738e04870b0b9c70142a7854e34821bac2a71a3d0dbe1538d1c86db0a9c68d436b854e3462155c2ab1a250da61558d1086cb0aac6874363855634321adc2ab1a150ab61568cf486af0ab46794355855a33c21a9c2ad19dd0cfe1568cec8677002c672433785ba3232191c2dd19150c0616e8c8885ff0b7464342fd856631aa163c2c718b50bee1638c58859b0b3462642e3859a312a157cc3d05c60abc61742f985c630aa17bcb110b89029658780a481132c2c04442f593962f744e742f190b629cc44442ef851a17fc49685f4824b049458a42eb9c3a21d470f42e79bfe000470042df99ee1bcc67c42d78f6a1edc3dc87bb050e247c4908b30858706cc58c4177961e05d40bb402b962a04840158126856b318c63282b18c122c6a156cce9051e33aa155cd071a1205d658c81750dfa2c82154ccf716d233e2153cd15053a345a06fc65501be2c7208accd519a6329c5b18ca8822332f40888cbe8017002c6678cbd197e055c00582db05ba333c08a8c7d191a327c00582dd0566333c08a8cd1196a32dc6538ca91936322c1738c7a82af32445b08c92822b32fc65e8c7316aa31d2005c2eb022a0b7464782db19020b5c63882c718c2055c15482ab055a0ac4153800b1f7e3ef45f8400b80162ffa153c2a718190ac615a8c16855b0ac461242ab855a30d2154c2a91889055e1618c52822b0b7416d82b3058e0b346518ca51922324c6468c7d18fe31cc63a8c6d18b6313408a82af055630b46178c29183a055c60d4115987a30dc61c811505bd0bae16e82db056632e465d8ca719520b9464f8c8d18fe0b9e6358c63169e3192172cca9194e32445ae8c9285c70b8c60c828b18350b8e1558c1c85bf1a4c58a42dd99060a5c64242db85660b5c63742b385b60b7415982af055630fc6208c39185a30bc6148c1d02aa306a16ec2cd189d0b6e1638c5c85af0b5c16682c318a10b5e1638c5e859b311c0018c48858f31541468c5685870aa41598c4285530ab41548c32855b0ac41568c2285630ad41588c14856b0ad41618fbd1f762fba161c00b17f90ad61538c0a85670aa41578c3085530ab41548c20855b0ac41568c1285630ac41598fbb1f722fb2159c00b17f50ac61538c08855f0aa41558c1e85530ab41548c10855b0ab41578fb91f6e2faa157c00b17f10ab61538c0685570aa460782ab055a3ed47d98be6855b002c5fa42ab854e300a154c2a905563edc7da8be88557002c5fb42a9980a0a9e5878c0080172c2c5f9400980122e9400542a580122e8c00542a380122e8400542a180122e7c005429f80122e54005400780122de40054005800a2d04003429d800a2cfc0034297800a2cf40034003800a2cec003400180022ce4001428f80022cdc001428d80022cd4001428b80022ccc001428796222c34596427f961e2c2c595427d961a2c44594427996162c3c593427780162c24004427380162c1c004426f80162c14004426d80162c0c004426b80162c04004426980162bf4004426595f2002a131cae300150986570800a84af2ad4005424d9566002a125ca1b0015090650c800a8453285c005421f9106001a10dc87f000d086643e8006842b21ec003420f9096000a106c8490005082e4238002840f21140014205907a002a101c717000d080638a800683fb1c4c00341f98e22001a0fbc70f000d07d6386800683e71c2c00341f18e12001a0f5c707000d077e382800683bb1b7400141db8db2000a0ecc6d70005075e36a800283a318ec00341bd8c72001a0d8c635000d06be3198006835b18c400341a58c5e001a0d1c62d000d063e3158006831b17ac001418b8bca000a0c4c5e3000d061e2f08006830b177c00341838bba001a0c0c5db000d05fe2ec800682fb175c00341718baa001a0b4c5d3000d059e2e8800682cb167c001415b8b3a000a0abc599000505562cb800282a7001c2ca800482a3001c2c98004829f001c2c88004828f001c2c780048287001c2c680048277001c2c58004823f000c2c38000823b000c2c280008237000c2c18000822f000c2c08000822700242bf800a81c700242bd800a817700242bc800a817315c400440b78ade002205ac56d001102ce2a380088163150c00440af89da0022056c4eb001102ae1ff8008814f0ff400440998562001204ac2ab0009022e151800480fb09ac000407b84d2000203cc265001101de131800880eb0984004407183120012037c185000901b60c1800480d705fc002406982fa0012033c155000101960a8800080c7053c000405d8172001202bc0b500090156059800480a702c4002404f815a0012026c0ab0009011603e8000807701ec000403980f2000201bc077000100d603a8000806301bc002402f80da0012016c065000900ae0318004805300c40004027805e0002012c02d0001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x324406f8c928bc72c4c09a8b15197a330c65682cd060332443328c9282af178c1808cbf197a055c1808cbd0c16178c30482cd195e325417f858b056a0bec171859d05f2309c5a28c288c170c0465e85e3162632a465686090599055e6538cad02ae0b32304cc91018e324a294cec10a523b0a0ccc199162d17f64ed865305e917ce15f82c504f117c606d80d704f117be589880b0c0e0eea2f6cb1902da0b0a2f5c9c917b6273a2f4cb1504a601640904577801215da093c1271629179e4d189ab166116762ce8c3a86030c04663451b8a363e122f2c51b1f05178e1808cc8856b0ad4633458b8b1631da2f0c1c71631177e58d86050bbb2c6c3dc87888bb7369c3de8da88bb32c8c258c4c109b212c22ebcb1b0f6e1bb43c645d584a20fdc34f81228ba7231c4628a990b6e2c5c0258b128ba30a1c002827e8b9f37941288de28b9b36d46d38b771b51170e737890b1ce1040e589810516b2040a26ccaa709b22c82236c29908d9018603085c31629171626b84a88b770f8c2bf82868b5f037411541b983722c62254c4b1170612a22d2c2830b47146422745a189ba12d212dc5ad117d094612885a104b62c622d0c8351629094658e825110722c522cfcb1d046213da111cb1d0462088c19dc1e903ce09e2191c61d0d410bf625f844e85cb0a2c2d242dd86ee3ab216dcb2309610ace58d878d178a1e22156c6eb0f090aae37c87b70f550aa6496892b04f90a9e58a812516a604aa088c38b070e2cba087c9cd17c22722005c2a90b3e0a9c15582c71a0a0ab419182fd00160acc16d82dd19ca334c6738c9105ca043c6498c9119aa334c6318c6501ca19b4589410f98d631fc0888c93192233546698c7318ea043c3438b148223323463d8c8b194232d40888cca85fb0bf464d833b022a32c2191c33b022a0c8c65a8ccd0016339a2cfcd231a590aa66a08d3f0b3e34bc1548d308b3f0b1c680836906ea0d5e6918d2a858f0d5c2cf8301199a0b1c1918cb68b3f338c1808cc7197a32fc6708cd516ca334a180c2c7196632c417282cd855e325a163c2af05fa3272157c3010b3e168416382cd0b3a0aba2d0c2b518d1167e2c58c788b3b167458a8c370b8630e22cecc3700c230e22cdcdf1000e37ca2ccce2b000a38b22cbce39113238ea2cac595162a3bdc1fb8ef48b2b3bd45098ef68b273d5c2618f588a372c947c0851b1efd16467d082a51f450cde7d480091f550c8e17e8ca1066e162c16d8c7c85fb0c8c2c882b505f916462c58c7a856b318c63282b5010e2c4a175ce1f05d62c8414d8e1c8b1f1bc43c2458d9632070c02884008b1731cc0518c748b13334c66a86cb0d8a0a1a2c3ce691cfa39fc0dace6f1ce2398c5c48e5a83672c640d9806b036916162da89df0865160e1438581852e09fa149c293057e09c22bfc859118d15f64f489e3166115ee28d850c8af31ee43db83e28aeb2454598457191ea23fc2df8567050e243c5984567921a159a2b7c6010f1d15b63c58b1a8ad71bc43c54569950629aa247cf3b091e3cf22b3c913050d15963c18b1a81170de4045837e8ac71d0c58b45618d5e0a1a2afc681162501860308b188abb1304227447588ea11dc13f455b8192033413c4559923a248c14345578d8e1b24598455594ea29c45378a73050e1b042a9c6c31661154679d8a771e79153e4e88bc113a5130e2618b228a9b058420a454b964612c45c284aa8a9311dc0b084548a8f2c74112c2490449119e2368b6d08cd1136188844c8a8b27dc5028b308a871d5c3a98b308a831d543ad8b308a7b224413e453b89f222444e5453787c60a1c42788c48a5b20443fb4529933e2664143452594f229f4598451d865a0c9432384b88a130f8c46045079aba35ca280ca0713a913fe30987ac825304a458a44d59646135426f44fb9646135c26f44f9840e083445f44f784462c7227ac495165d13c658c81bb16da1002277ca6517ae29a2276cb15049204aa275c6e90dc1129648c84a489cb1a2434983b689bf12a459144d39ed60a847b644c596e2088a25dcb1d048a109225cc88d13a112ce760838f1d85129e79d8f3d15062a1414344a58d662872251c12b1629107e20f8b228147028c30f8b14893f3a4c75444939e020a7c78144899f161222246cb8d0a1510b62168f94891310b47c9448794e229bc59844858c8e19f223fc5190a1911be5338b20882f083c20b445f8f6e1ec222ecb170e8607d43a0444988922c5a0efc1df162d113628c8506889308040fc873e82f313a40bc444786962df41a64443850e0f8c445884f118510f658c84dd080110ee79d84791e7910de46788df118110ce45f8bd9117910c64cd8b30885b3e3c1518f90885310a458a41df83be07ac39f442b920e2a4c46044298d422ee4351441b88362c4a213c87311fd109658e81e1044106ee0dd8b188847191c210ca071399107e54e84aa883b24144838b30883719ec5dc8678883321d4590441783b209f220ac45316fa1152209c8f717b223d2208cb1310221022207c225163908861108b1c881b0a8c2a644099626277c329867a82e72c640b984d705850ec615e83b0880f05cc232440582c2100a1ffc3ff1085100e1c6838904fd10060da8b1887ff1f343e583e287fb205440d8b3087f323e45eb88fc87c72424481828687bf2c740f3822087bb16cc48488c28777) (ReplayFast.packedGroup 6 0x41a391c4bf056e12ba38cc08502110e467888eed07211c5e74e8eb68e2b3a7475847139cea3a2a175c2eb1cbd1ac67258e5e8b37392c73245978b36165a357cdad1b851aae6d68dc88d53160c6cb46a79b06365a352cd831b3912962528d72867f0cfc6a746a39a6a353a350c33f1a911a5e69a8d488b9f173c3588eda8b9f16643578ec88b330e143558eb2870b0e143548e9e870b0d8c3538e8c86c70bec2e78e7685f70bac2cc8e6085d70bac17d8363070a3852175c2eb1c990bee34982fb0d4a376a349c59d0d4637122cec5930d4236ba2c9c5830d2e36622c1c5830d2636122c1c4a50b3a35d2252c36b0b26357a1b5c33f06d6352a19fc35b067e34da183c9e7053e1292181c3071222245c18185828da3206c15289e915362b0457a46bf955a1ca2313cadd1449172656e893a8b232b74313458b95e21d9228dcaf10b9113a657786d087f72bbc550430b87f60c2a054c3fb0151023e1fd808e893b13a424e42af855e1afa171c2af19860b8c2c88cda86b70abc1ad858b1989134e269851a8d77134c35d46b38d661aea388cf391e911c3e79b8f488e1b3ce47a3470b9e6e3d1a384cf171e4d1c1e78b8f248e0b3b941cb47039d7e3b52380cebd1da91bfe75f8ed28dfb3af476946f79d263aaa374ce6b1d011b8e7368e808dc339ac74146df9cda3a0a36ec36f1cad0b9e6e782e68db7374417346d99b4a36e236bcda31b711b566d28dba8da735ec6c7400b801635aa366c00b1ad11afe661835a855f1afc1578c988d7f325465743379f320cda1bacf97066d0da67cc8f9c86af3e5c7ce415782ae354a17cc1571aa1002e0ab800b1aa90b1e17c8d3882af1afc1ab837506d2055c1638d028d7f0be469e46bd85f234ea19bcf9b066d10b67c6842c8a373df428d46bb9ef6146a2f2cf790bc91ae67bb85e489a73d5426946b39ea6134a2bfcf510afd16567a7857e8aeb3d342ba43979de60e5a1c9cef10725124e77784930b2a3bea249c4931e0d1ac676286af9d5e1aae74d86a99d121a9e73985cf9cba16661758e4886df386c1b7436d9c320db21b2ce1706c9165e709836285d70e142cb85991c220bac71045998b3238ba2cbc5971c790b9e6f082e686a7377c1a942ff9bba0bfa2cdcdd905f50e1635283850b36375c2e78de68b37166c6fa46a59b821a8e6d586a19b2a1a5e6c086939ae216766ad85939a8e0dae19f8d3286b73364171433f8b22164c1b5835b19f6335c19f45939a4634922c8ccc10b17325465542b598520ad21cdcc2705690cde1cd83370b223e9a19bc3371f5d0e6e1cd858b0b223e922c5c3371f59134e2698f690b263d7a269c4d31ee515fe2bf8f670b263d722bfc4d31ee115d62ba8f650b263d6a2bac4d31edd0e5e1cb85951dfd0e5e2498f0a87270e4c2ca8efc8727124c78443918722165477c439189263c121b7c36f07220bac71443918b3238da1b7c5971c890db61b6836f05d6389a1b7c5991c690db62cb8e4286cb0d941b682eb1c490db62cc8e3286cb165c720436386c60d941758e2286cb166471843638b2e38fa173c2e706c6173c6f743638b3637f21a9c39706a6173c6f643538b3637ea17fc39305fe173c6f542ff8b3637e217dc39105f6173c6f442fb8b3637da17cc2f906de055c67f836485f3348c69442e385c60db41b1835319f90b8e6918d26856b0bfc2c582b505f60b8c17c859c8ae33d8426c8f6287ef284c1fb8b148acf1ed43dc87bb0f6e15c443482870b7e23e42b385748afb1ed43dc87bb0f6e0a1c2be857e87ff001c1ff4569964221a42b445f980022254437884c8beb0a342fc85f488db2c843ca879114c10a4e590853108d9026e000829280ff0a3405f809b00fd11fe592847e8aaf2c942a6c31108fd11362268b2489d70a3c275447788ee15322aaca6f14e2155c2aa4687853e268c50e4313851a020c189807e84bb094412e432d964a0cb41d142f1800a0bc2254c4a916451a0e1bf8b81070104ae333877105dd00b658a802f005a04aa1bec38316a60df233ecb130cfa2ec41db468193962efc4e9467f96361e345d9878a817b0a5c05e450b8a162c92281c503164914362868b2488cb1194590467b8f122c6a33cc787163519d63c68b1a8ce7001c42146718e922c5a336c00110990a861508ab88cd7298c590465594d62c82151c2a315c9192600288888c872984590464194d22c822b9c2a50ae504260848b128c7f19ec589463d8cf22c4a31dc67d162518e63fd8b1c8c6f1fdc58e4635852e18fa052c0a3014909c600082708c43028c58886208c670a7c50e4159851e0562318c29d0e3118be146807e821b04345894105820a2c4a083c1071625042e0858b1280670a2c01941b7836e2c62235c46b164111a62348b208343068458b419b83362c5a039c00300e506760ce8b16833f067c58b44ab89562c8a257c4af164512b62568b228c5b0a3c3704267800e099a315c745162d18a639f8b168c4b1d1c58b461f8e822c5a30cc2a515e900260048afa8c1f1ff458e460d8f0a2c6a091c123162904860908b148c1714145924227844e2c72304c28d0be9178e3548b148b731ffc58e44818d4a2c5223dc7f916390d563fa8b1c859b11ec2408b2e8097012c2dc8b1682af0d540ab8cdd19be335466981150bc6055c66e811519a6335466f86b5162a32fc6618cad059a))) (q (q (ReplayFast.packedGroup 6 0x11cc1c84575873615d2249c47309251af616f86bc8b2f212c2cb436590960d921b6c84b06d91b7642586dc85f30b7c17c496985be0b1a19fc2b505be0cfa0abc2df02ad0e1615a884b05be0e1475842fb85be212c15a82fa85d70ad416f884b05d51aa616f82b50d51164e16f82b50b25166615a884b05be16621b1c2b505be212c1b18e8a8d430ad416f86a08d270b7c15a86928b3b0ad416f859d1b85129616f82b509490dae16f82b506d50d6e16f82b506b5045616f82b50229160e16f82b50b063672369c00b0da51ace1cd86b289a70e6c26946bb87361aea2bfc39b0afd16561cd85948e133c3438447079e1a1c1a1c9c47307250e5e2398ee7072d259e7868f128fab3c3478a464b8c96193c13e47d18faa1f44143496596361d9c4b1c7b90565258659082870efa21a42374419962e08c40cc429b954e137a085c29b083104260858b430211218e437886292bf135c0b782c292b72c54062812692af0c342018446860739bc1818e7092ab0f24223494b99aa1ad466948859d3212cc4424949963a091411349479032187a4a2c2b505be3514252494393fe27523aacd5710fa1d5458b493b9c8e1ac249cc39b1e6a228438886bb0b2a249e21686b90912249a49ac7a917961e9a491c88b111e09f23b6c76d1635220e3dc86130f551b364048b1a80170b7c36688831a8615c4491800a91070be4005457190fa34ba16fccf719f215c416f8b1a8ae3058c58b439b8ae22c8a15ac2b511062c4c2db839a88e73bac7748473125327cc58949279f3e0cda491c2c702ad196e32d86170c112486592891f8a6211fa0c7cb1b0f7217740c787ac87a70f4c1ec8b2e8ec706fc3b1491d87c20efa3fecb1d01861ff248ac87f029a09fa1bec29107120df2489ccd5026a334a10ac2150c8123de1e483be91df196c32f827c80b7016c46f48e795b6143246fc03d0065236e4f083c913a123465d7863a8fd7184c3f542b18562181c2234847919a2ebc3c543e787ce0fdc1f188470f251e2e58d87b70f15233658d87b70dde15b245ec8c1043222fa45dc821081d07de30681f70cf510a658a85bf08510106020803288532c5430e8428812721bc13e40818126020210ac2150c85143e29385110a1d22e659188b7898212aa206c52b081922d62df8b1904922c52414c3e310520a1a422c3e3108920967478ea71d722092459c3e3050e216c46348439086231a428c90910a122c630e87b2915f12dc59748ad963a091411048a79e6a1c443ff88a19e863d1421d8f291e5d07566ab81d51ab1227e6d387c51b5122766a28696913706a40d0488996361ee430282e2902b2c6c40a87b50cfd221e2908572910b3a8427fceb51d950b8e58d8679178619ea157c3e30af213fa08ac2af022a0b8a441c39b00960ad2440cd570ea2356243fc085071a111a43ecd57038e35621cfcec1073e3b0a43dcb1704fe1d1c02181a090f318cc5984877962a0284090487586ae0dd2432cd7f1b0d1f266d387c91b5107c63d681f10f4d218e429866c90bb23e45ea88fa90af16fc47c48518b662a743fa484d963a08c4207414996361edc0a4484b9c1a0a1470744739dd20f6c775447188e611c2424c235045e2cba423c3f707d60fe42df8b14904b1c0c39487051dc21c1c1c98824907f1ed441f4845850e16ec42c88439756231211bc7b70f45041604386070209052658d8237046215b43768b16828b33546698145029209fa0fcc1f90ad921064208b1489c313842bb48418492048241fc7bb166118be75c8ece81030204317483d964620ee16087d690732c741248220906b091c21240ad815a2cba418c3e3050e219c47f482990b6230a0c0c61f03021892412c70b1e2a1ffc411cf2110373ccc7a143a7874e09fa3ffc6b30b2a10b435c835709120dd23fec7fd163911c62388b2e8ffb08c42a347fb8f720a1a3fcc7b90c691fde3ac86288feb23045e888c28fd71ee43d647e98c0a25aa3f2c7b90c2a1eb20c3cb130b6223040d88187175e157a3f0c5fb0c1106262d988c10312158a2d3c5a705c907ce10181f30f5d1f764308183917e060c46347db964613042a547d9898216823ebc7c716451f4e2da8a99117d1f3e58989eb0b6a2c4c30388190c7d1f3658e822f0f9708fc20747c789ba137a0d8c187030618ea067c60d036215b2065c0cb019e09e23e1c8090f3a20023e0c4d909ba23d23dfc1850c511e960f281e30e551e8e37c87ae83432c5c0cd8b67034105361408389069d052e0a6814b165d0d561aa8bc90c711e862d582e48f3f0fac06283be89df13bc590479d8e3a1c6c13e479b8b5a0b923ccc16f02b113ae38d84ea88bf1be422f4793850e0f8c43488fe8f1b15e41f1878b8dde19e23c4ca1f144209f23c3c8550cd91e1625f84aa8f07184c3bfc7b90ef31ec45e387ac839f287c3bc41c98392073c201477d94e629d414345f990aa17e23bdc2b116251de642b85f88eef1d343a38085088d1d9601e80cf00651d8e0b0819e8ebf2c9429a85030ebb07940f182788eaf09ec13847539052200c31c474d837e070c2014749846208f431c416d82da05623a3c1bf038609fa3a2c0dd07d60efa3a1c2450e8308c4115446788ce2c82023cb17008e1cfe0e1819c807f00fc01946598cb21822395c2c9059609e2394cecf0965043639e87370c1d041e589810d169a) (ReplayFast.packedGroup 6 0x25c13f47098bba1c221a9c15d089d015e1a38057069d0bfe55b82fe856b2adc15a42e7956e1b546d082e71b6a1b746e586e906a6127c40e86fd1cce1c1473e870b1d22264c3ff4597956e165a580cab706a51b6e55b86da95ff2adc17342fb956e0bea175cab705d50d8e55b836295fb191c4ef89d4914f229c13f439b962a030c09a812685130a2413840db9e522c841b78f3307361c4478e87ff1e3215447a1403381b601640194afb8a26145c55a4af98a2e15ca57bcb130086041a029c38300a60de257ac4c3098222f4578c5b5162d2bbe1fc88b50f252bae503866113b22732432cdb50b9a176c4324ae5963615e433f4ae3962a017c153498b881e13144c54ae187c616ec2d987f495bf2c8c26484aa915b2c744a48b5b11591d666ab87591ab1245e73789171ce12b76590864317ca19aa4bac9d912e92b6e79d8f3d150a0f0a477c8ef04fa224c4e846258ce22eac3124ad5889e058e0b18b1a902727645624805900a204c5984acb800a0a1a563c2fd097e01be0378456958b27fc25c45599cde156473844079642138c2034173963209140b94ab9964a1b1e28585188d0f1b0c34346c18d821b1c2534ab79baa08f46e9415782ae35146a645339d0e3a1418a43c39e7611e479e42ef8c9a0bba0c2c185050d0efe1df83cd07862cba203cb210a66101a55ac1c503822cba505cb310f762af433d473d8e761cf430649939d4a3d0c75c8f331d9e2a2c50049679a621a8c58b8d611ac621f46a1869690972c740688231098b2c74262840e906b0aa450547d595a600223c6c83516391c260fb82868e0f0c4408883808db31ee43db83e68aff094412287ac8863264c21841d39e7e15fa0e5c1cb03a6100a113cb1d09ee2d7c11342a395760a8a36ac6d90daa369c6d48d9f16ee364a2e7c63b035e18fa249cb15197a0c0408a43978f1a2c6a1c8c39707210d961cb870685ff0bfc1b242f985f235920abc1571acd0e463ea870886df1f5479142df89263b1c76f42b58722212c15a82df0b9d0db61b6884b06de3962410c36d1ca920761b68e528927124c4b343939dc60e4a332c0c70cc908f640e8b1b104208f4589481d962e207458d4663818e198c58a4a9d8e562a72555c9eb155529f653e8b1a93eb27d459147638ec62c5a02dc0c100b5218e4458862908f211c58d48bb901622ea3a9c753163917e650f85f88e471c8c591403f857a00fa559cb2305761e12558c523158d237e02c88de88f3126423c409b861e09ec04d489f913e2c722fbc76b0bee1844304435586aa2c72557c76f0dce1c6c31641cf9256073a044c08701111d563aa8d588d471af43514aad84a220b420747198e322c4a555c607154d2aa62d888c4954f2184561896a95431b9c3064a9d913227644e840d393a2153c207865701a62c4a546cb2307621e12545cee107252a1e375862c94fb1b943db86748acb2c6c2b2860c81bf0fb41df40d981aa036413c40c7818e037c5894a73962a049c5a381288e0b1c1438348df8182237a535c551164129a61b584a50a0e21f46a144a3962a049c5a484a294cf3b2c532c9671dba124a531c81114a529866ab85411ab11ad609c86b516290516010801f19aa334c0a281391626252c58a4a57905a2c52529c47b179e18da524c43b094e2c82522c17d050d28ae7378b891ce128964d1853d912614f2285cb250c162e3c28549fd93fa2c62403cb1d104e201c31c4a1d826a1b14589410982122c4a2b2cbcb0ac9251e6c985db1b3636c2235cb170b6a251a234cb2109ae11a45c0846a81c303843954973962632a44b948238b2a1f544114a1b930e1d1a50cca071629285e58d88190bad2856498893304f9284e499861b0c110b360988133059a0ea2457c4bd115d17366db85cd1b26366a44fc22716b608822d4cb1310322842172c5a905c91f2644f87c9050d284658989df0b6a18ea505c9db139513d679d8f3d091e13d23e8cda70fa236a2379cb170462066a0b1c1630de62c5a4d6c0bf018209e223cc479092e2c8413f8a83135928063ea8f2093fb13741614619901a2a5430c49fb96f60d2a4fac4dd0e4511ae59084d708d527be334866704f927b614089c693d304845ac812293c727844ec834a939f2c7433489b282bf2c6c0ae815f162e202430649c7869e2d341a4452d963a1e7429649b3823a045c4d98b1c938b20b43d349bf81420dfa3bdc80b0c0e18fa043c0870ef526ce404879d0c6d11960b78464935b000c14349ab90e219b24d2cb19036e2d1c0dc49a38ca6277c4e5499f901e033a4cdc8910f0d263e4f089d9068d262e12887ae88232c4c2da841093132c5c0b1819c901f2024407819a930f04940278120818f031c332c6651629260e2e18e7892fb231c0c1821f050d25e658a812d012e049a1d1cb2503c20e8a2f1c0a106f11586356856080db0664036819a89032c542408bb50bc525de44689df13990c4e0988133165d026604c827e813f027c1894505964a146428243db87920f6c4bac88d0a9d25ce08a835b122632f232ec65d0e3a17043cd49718126104a4b6c34517160d1a03cca070cc2272203ac07900ea1002453c29d050d1fe63fc8286904b279c4f88b3087370e6c4534473873611cc7868e7f1d2239e441242c785be351458c8b171a6221f41638d4d1ac11ffe1cd87fe8e0b11cc38243919e1a)) (q (ReplayFast.packedGroup 6 0xaaa611cf1908e5307e56c8c1e9843170c17f4a0b8a46143244dca0b16350846108889a983f2c9419285029317262c11e867a8d5f1abc2cb45819e763cf42538499092e1602025cb170096068260ecb1d113e103c066833a96eb1e4c5ba88f8977716c45c14227963a151c11381e701b125ae4f48b14843f2eec58a421990d22d9410f821912d5306e11e84f698332c94192875e93d3028412989e892730fdc420492782a6051c0a889608aa33ccc49c87111e3a3c642a88926982f0dbc7994c159e763cf4540825716610bde03082f690eb3ae453287030e523c743828a8b1e5e1c2c43a46af914e1aba543c769150d0c0e79d8f3d150a12641814c139e660e4c500417f82fe18fa056c161015930465428478980334c458b8b191a8a21f4600498393062d8a2cfcb1d01a2167a5ffce630c212e665cc8b14873b0fac5ff4395872a0e745974c0f861a04443414bf59cb6170c5fa4c0d9b962c02605c767101618e2604cd6116bd301e1958bfe8cb717fc32d46119cf22d8a2fac6110be9301658a887b07520302601c9d913de0bd2600c6970a0d012e0258049117d1dae32688348cb71dac32d4bff813a0de25bfc9eb16fd2f665ec8f3c90eb280479f8f330aea3d0c2ca887497fb141c6c44bfb962a32f44a5858297f30e444d7ca6501b5229e28386a68bcb3b04761839f114d12262f28488914f26bc4534bf78d4e2ce217fcead1b3e21946e58b01103a366c6d886e31cce371c73e82ff16ba393c37b8bf59cc611ca5a7cd89169d2fce0028588969f364c4a38d9b169d2fc675a8a6697df371c17f40538706014c04c4bed9d722fae38187290e0a2a2c3858a011e66249e7a18595124d2fa675c8a650e061ca45458be78722036a5efc141165d1a4e349859697bb035c04e812097b71c2c500881b90361ffa5ecc497093209fa5bfc3e316fd2f562d888c0979b3a8c75a8bcb89663b2a5e2cb170a222adc55a823903352a1e37d8a868183025c539403f80b2030401f4b6d8cf619e411e8b6c9787090c092416d83c605b25dfcb210df22a143354bbd8dda19fa5ddc0a113d10cbe2918a690c1605741974bb395822af45984bb18f3609f25d7c6b10e252e9e3b4876b04f92e964f48b1497472c9418c8b2a8b1f2c6c561858e97430c941e5879e973f115c229852301652e76541866a81bb2c7406e88389737094444f4b97972e2c6a5ccc313054d2e5e5618b958de215923c6c6530c8e1e3458a4b89978e2e225c8ca0713a105fe0bf83ba971b181c156cac305591fe619887f8971708f41b141d38676140a07ac70b1402074a078c0f501e121d626985e510e9283e1cf827f07333b041cc8ec28013283c0044b89828e05445c140f181e206620e9cf331e3a3d0c79781d3124d2e1e0a1814f17052e160ba81ba97072c843be865509de21a437c828697031be42774b7f8fea16c42dd4b7d852e0a1a5accb59050d2dee175871296f3281c28e4b77925e195c4e88a070652036458a4b758b6205a431e4b7194f62a045984b6d82c6067a5b5c6510b5618fa577c3e315dd2da630b845e96cb23ec5d688fe96932b0c42347cb963a08b43e54b45924a27fc4e8490f8f721edc41f890f050d21d6216848910e91ae635c84888bc3276c49285e0956f144428a8b2e94d3148c561844e8bc3191c50189d08a67178415040db9692036a063cb45018e29a215ac533018e2d1415a42e78a662d241734939969224e2239c533169211ca4a2cb45018e25123ffcb490ffd1c4e29987128def14cc37b449f8a66127a19fc0c7067d0e1629980c7168a2adc1c242eb818e2d1417546a9818e2d143544593818e2d142c945998a662d140638ab70b311a8606386a08d27031c5a286928b3b031c5a2859c894b031c5a284a486d7031c1b54115818e0452283cb450a0d160e5a280c70b051b4e5a286d280172d140058d7b1b2110b65a4842c89132d242444b638a663a3a5b0cb451af12d7e5a28d7696bb14cc7484b5b93d616dc31f4b5990d21e4c5d688fa96af05a42d8868486c70acc1b14b55964a1444293850c96a72c942868b730c152d4632285610d091fee3db87fa82b305740ac43638cf619fc2918ad48167058c30640ad88a602b422780b308a50bee5a28533018e0bec3898a2b06c5249e5a486bb124d2d3e6d98d7f0d4d2d3635386ab8d560bfa5a5ca0712e90fc61f88576888311042228346945728ac72d4b4996922c847c38ad91f112d267c3853f1f112d1e6d085cc839707240e5811084070eec5d483b683f3080c0fc416d82ba05b25a2cd6d0eda35ba5a0cb250632141259fc13d024500be017827e96133b2c584489794023cca44ac895112e09f259ecb250a6a113259dc28305f92ce63578596966f0a0c28c8456966b21a447d4b3388060c441a84247848e08c4061822a92e705840ce435b818e2c5465f891306d50c06063835b12e5031e6488c930602031c58a4b2d903a399a595c5190a0a2dcc28648938ede1dc413e435b86b604544a58cbe88cb16ac44989df11890a66590829908c92ca658b803d0331229e1cc89a9114d2c9e025804911892bde589812f15ed2c7e1c680970d052c460b18564961f058c33a4b0d9cfa161c7378e71122e393c48887d116170bfc6d88dc696070c445814b0994ca3c72583c37917160dea582c88514c92c0e201837d06fe) (ReplayFast.packedGroup 6 0x2a5445b84a10d02272c57388ef0ece2b0c4308b1703ce07a43ef83b1119a177c1f18b27118e106454786be952b137472d85c30bb6364c698896902ae362c6cf8db500161b5c58b887d022a1a8c6048d87128e2c041b686e91226031c35386ab1042399c73e86f709ae3dd426c859b1d5a3d2c24a88ef9b7a2ce47288e630c22315c75c87030e522a2c1c880db14ca2f34389871f9a8a0baa35fc163107e15b2340c5db164227bc6a289e50d261fbc7288dbd1cc60bac636465f92ea28144fb87671586223458b89d910c217f4303880b108e2b9c33d89650aca0f8c41f84c102c62c9c5478a6f0542071c0ce404b964217e444689d910c22c5c58e87fd04622c543408a070cb6274406988ef0cbe09440d489e50ed21e0c38f804b15de1afc54a823715e62b4c57645339d960e4a24ac0c309290ab65898b1b0c0e2b0c2998b231632135c59085f9111a276426c8b1712760ab457c880b0ece1dec4b281f70aca16c41438b9316fd2be62fc8b1d15f2306e0f381e9176f1cac45c4b93944e249a57ccb130c0e276406e8b150cb622e416483bd0cde31a427b459b9586223459089d910c227fc43987e90b3524ee15d8ade8ca32f341c9459b97da23fc37c83e28a672c4c44689d90c8e2c54299878d158a27441fb8b1b17261942299cb1316462c6426b8b21162e276426c8b1b1586181c2cd865312ea17f440585ef0ef62d6c4fb8a0515ce15542d884c10a65166e5918b1909ba396c2e18b1710fa34c465383010d4630244b481571b1a364c6cf886500161b546df8c0d06da1ba426b8b1b13b235f46c3894717de20847338e7d0dee2c4c58e8b931d82176c76b8b210bf230043538b391ca2398c3088c570dfe166c5628ead1d723b3c5458391127517a601485e892773d2c7ba80db14ca2ae45e681e703d21c4c546893a81bf031406f484b9042399a326cecd072501fe0f2807e898b2c741188247098a212c3264a198c0e202c0fb4a0984762be24dfc9bb0c711fa64c687e88fab2ba450487d48f632edc3d846eb8f12266c13e465186221942337cb1d05162dac19d8c1a8ca314d44df459b9636181c561859a8c9b199450c42ad8c0e2b0c4ec88610ca2193413e86eb0ed20ab433c866f172315e446246478c8e2e42638c66501b2286650c89d098df2ce47284c6d8c221c4c5f4cc57179a2fa23a0c33b0e8131ae3b387fb0cfd2d3e5e684fe8d4b1a9461a4103919a1e2c11e8087020504a658a80bf025121d63b387fb0f1d14ce58b87670e12159415989271312243c41f8a270a65166e33286470ca2193458a827d0dd6159411e854716310dd66988ca706021a8c58b8b1910fa30246008d93169e31ac5f78b391c9e1ac42cd8b630e26315c5e6887486af0d5c1ba4b8993121832493cb211712249a635cca7060230046be86a698d309f411e87690559319e7278c65928e2fba631cb1313d616ac3bd4b8d96361dbc4058b8c892b08c424a433d8a2e0cf2630c1150d2d2d0e73387f99cfa2d82214c607162a18742b087f9162a283421485bf04a22d0c2404bf7864a2fda244cf1f1e5e3d142ca84d306ae12241ba45af867616ba0a5ccd50296334a609c7ff1d96304c7a14bf78a62140a3e8c61116c6245c35887d1167115d658d8d7d0bb62fda244c4890aea10ec79f4c5f9c8e1daa62ecc571d71316e4ff8974825302740944bed96422b5c4398adc8687315c5f6433d96260cf41a185130626042262ccebb1d9d2d760508a728ed7166c4c146db822e1daa1b6c6db06d92bfe57f836c8dbb1b6c36e442d95fe1b721b4c42d06d10d5e21683568def2d7437b4c5796ba3a9a5b0cb5d1d490be617c8b6082af055c5b04b019b9a2c025afcd6316bd14fe29f8ad916412f1628a8bc48aa7154c79d4b7993be2de25b6c2e316d9302e6058b1c97bb2f7458a4b6b96d62c4a3c6c6650f19091e0f0824696b72d6c5894c3b96562c9257ac4bf15e907b63b681ec950f30ec58e465b925a196a4f2ca21150d080e1018b128d0f2794343465d911e19724afc95f16311dce3b98a210df613aa01ac04d006a022262ac043025e070c028807298a7200c20e4bc3962a0c4c5e18b2e815b04c40998313015a2adc2488b6692b72c54189895a98a31bec4e24c4f90162c6a5b8cb711e79271630e89c48b3b0ea409242ad855a2c6a2cbc59d0b2d2f665ec8f3a989b29ec79e4c4b9b7a2fba624c7671001311e6d886aa988b3cec79e8a810aa73cf425386c114f6154a4c9c6fd103a1c14733870b1cfa1ffc5ae8992988728dc306477b8ef62c4a620c6fb0ed21eaa61fc6f9066130f6100866a90371c2c40d4bf9964a14645a98bf9089d141e28386a497f3057418f4b438cae088227fca8b17f110d627f8392885f2c5c2178435033f067c5a1819c858f0b1c5af496792ce2d7a5b1ce7b16c530ee322882d181530e6128860e986f0ea45394c358bb636c2249c49306021ff46534b9397262aaa619ccd5027a334a3b5c11f0ed52d9e22b8b6708a10f36265851507991256124822a879b0f3411d8572815b04c409980ad0751123e58a8b1b162e3cec79e848f150a125424b849906263014539823d1686025c1e187470f72262433f4c31825e070c0394c2f9e322f6a108c03d042130b642c8903118930ae6698bdf827e2f7a614c7fb0f2a1e4410a4c278f0608dc1434c25976a)))) (q (q (ReplayFast.packedGroup 6 0x2dac31f85b1174e2c6c78c83630f720dd65248042834f1f2c41c83df0a8e22ec3b681e9151a08cc1b18e470f6e1ee42bc8e4f1cc6069c03e837507ee2dd21bacead1e521c1c04b83c30085069e58a82490b8639f42ed8f291cb60cec02c81a707ca13d41ba41a79cfa176c794898707860dd20accb1d162e005c0ae81e702b2089c0d3823d16b606721ffcb170982027c255893a813f2c5c025803d07fe2c642608b1b0ece2c4c303880b06c615e43da87b90f761edc4f584d709562264590809f0a9e268c20489f7140a2b9c2d88b31050e146453c885910d2113c32481630aca256204fc4d909ba135c5908899162627ac58b84c11636181c405876706c61edc3dc8579013e2c5416486d90e5617c404e8a730ca610242f78b5b0b6204f435a8aa70ba10ffe260815d0b45027e589841b0b622d6201ecb1709822c64255809f07fe00f462d8b170982027c0fa84aa8a0301843e0409f9632137426b8b21007a21cc58b84c10956226458d84d915ae140458c84dd162e012c2608b1b09ae2c8401e8ad710e612ac44c84d918b6027c21745018ffa2a7458a8251141a18745b28935130a242461f447386761252217cb15018a0fac217409f8ece18744168b650af21eb201ec311162e130458c84ab007a0ffc01e8535162e130458c816d095607d44ba83f7140e2c5412980a1043e0de402c807d135a09e40f2809e87ff2c741228a9c83eb0b241658c18807b3ab4698896902ae2c5c02584c11afa362c58c887d1a8a35346048d871b42173426e85c309ae12ac7a58e5b00161b5458d8f191b26251c2ed8b0106da1ba401e8b1909ba170c72d8d3112d2055c58b804b098235f46c5887d1a8a35346048d871b42173400586d51636251c580836d0dd2176c6c98ead09ae12ac44c8f4b1e523c643b3847300962c6426b8b17098212ac4ec8b1b0ece226459084dd09b20ed41de842f140e20b43ea85010f062b9c32f823708be2b6456680a306f2042c5b287c1083a1a2440183ff03ea2b92239ced712ea289c1fb8a0718022c5435389130d5620847338e7d0dee2e4c6de82310186092424a8763180a25e40f481e7003a2a345ec8e471c9e398c021cf7508e500f658e8dbf0ffa2a741188bef197a06a43b18821022a1bcc7338c01009200f40218e7d0d4e391c50786f71672393c37e86b10ed61c4c62b8bcd1d721ca41b2839317763b5c5794bbb859210625c9c5c31a6225a40ab8d7d1b1635346048d871b42173400586d51636251c580836d0dd2176c35588211cce39f437b8975140e32fc50289f71dae364c7568b391ca2398c3088c571d721c0c39487051516114c4d18ca905d62be63898bcd15e7299453dcf7501b5114e75686111cfa315c75c8729151625a40ab8d7d1b1635346048d871b42173400586d51636251c580836d0dd21bdc38187050bb6364c7948b2115ce3dd423980db1e763cf45328a7b15022f34598883f0e26200c17583630c0e32a2217cb17079a136c26884c1162a02b4539809d0e5605742278453085e2bb60d581a9054d2a7658e87fd113e213458a81e903ce19945038a9c95a70b241de833b04550e561ca8b169557276c3c68b44954f2c5c0b0845300e2067254ac1e503c62a32513c115060232fc65489db0c8d28663038b1293ab2c6c3db87690dca19e249dcb1d059223be16588b786762ae235fca1916351a1e1b28eb50e16304a2cfc60710160d8a2cdc52316a5131644c84aa89432c6c58986070ece202c30681630b450e664828686872b3b04761839f07320e5411c876310f5106658e833b0b3d0cf66158cd4855b176c35541ad96020db2081c9eb09b20aec340404b855a2c8c58c8b170096040c19288b705920b2c3af4103962e276444684c512ea281c58a83f718b6094c10f8059014214d445b816d074223bc1bc404b96362b0c1568b231632137444684d71642276443084d9162e012c20c87670d7e137472d85c3162e24ec72385db1a6225a40ab800b1b261b5c6be8d8b1b3e36d436e86e910fa13644ec84d7111a21845908ac308321a0465483010d4630246c38947160220747338e7d0dee1d9c2cd83251d5a3d2c26d84d1018a289c45b84a105920b2c1d7833b1b7a2fbc7278e630c22315c75c87030e52040c3b38ac313b218143dc833d14122a9c5b6850d035a06ac0d48ad90a4e1eb4189882d054d040e54a8661140e20b44ea87d515ce040c484890307c6309c4668acd18a5040e59383f9020616fc3c94a95922632a47ba8b1710fa34c465f80c70d4e2ce43588713179a0e4c1c880db1a8a0e1425982de944f031458b893b16420c9444689d90a16140c56c833d0ece2b0c43086071556202c423831b12ca25f41f18a271776231235fcb150cc2281c41689d50f061f5457388b7075e0ef432f878b119a08dc11e8803159a1afc0824a8f940e20b43c1865e8a03198428048ef80fa1d7a35fc41d164d197e1f1865f0f251a063b38ac310c2181c40588470aca25945bf83e3144e231449385b10e11197e2df83f888332c742cf8c1a80972c8c26c8b1909ba135c58d859b1d5a176c698896902ae002c6c986d7055a3d2c59085f9111a170c72d8b1710fa276476b8d7d1b16367c6da804b12ea3dd450389f7140a2c5465f8913022a1a8c6048d87128e2c041b686e90cbe32a406386a70d5620847338e7d0dee) (q (ReplayFast.packedGroup 6 0x3c647ba84d904461d9c26d84d109ae2ba46a28c0101b2394473181a708a60bac14f8ca9178a313c3038b1105f9014e1a18ca9018e03647288e63034e1c7a003c053105a1f545758783140e2b9c32f823708be2b3456c80a30d2a14343e088f9021610741bc800707ca2ada029cb25007a253458c84dd0b86396c58d85db1b2634c44b481571afa362c6cf8db500161b5c72386dd0dd22c5c43e8cbf022a1a8c6048d87128e2c0440e8e671cfa1bdc4898b25007a24947ba84d709b2088c2508b1909ba170c72d8e471636176c6c98d3112d2055c6be8d8b1b3e36d458b887d197e04543518c091b0e251c580881d1cce39f400586d70dba1ba4592803d124a2f842628f7509b2088c3b3892f09ae2c841188495043a1d8c2d180ad067601f42f48ca90ca6313c30385df0aca2e7c247816307ee113c2798052894336f45f78e4f129e1464250844f01b2058c06385f10ac9165e2628b1b0ece2c544168783140e197c11b8ad908fd0f0e58989eb0785105e4468767151d0e5e58d8b130c0e1d9c40583630af227ac590892b125a10245b583970b620aa45cf87fb0df621a442c8a8308de192420b89410ac9145658d8ac310c2137426287671afa135c5908b1710fa364c69884d91dae2494495892d17c20e5c65483010d4630246c389470a2a20b43ea8aeb0f06281c573865f0ace29d437c86ef119a08dc318823d10062b340e3841d164e066a28ac4dd0b86396c58d85db1a6225a40ab8d7d1b16367c6da800b0dae2c041b686e91d5a135c58b887d162a32fc48980c70a2a1a9c15c82bd0d5611cc4108d451b7a399c2cb82eb1cfa394438986f71cc618445f4451589ba170c72d8b1b0bb634c44b481571afa362c6cf8db500161b5c580836d0dd2135c58b887d09b2391c340881d1952399c0638e7d0d4e1bdc28a439796362b0c4308767171a202c303827d0bbe15941cb85ab146e2322217c2cb09b2088c3b38b25007a24bc58c84dd09ae2c8449289c11372270c1da842f105a1f543c1865f046e117c5668ad9183e028c19d83790c721d4c085880d083a2d922f8c80b195117a637b84dd1c8e34c465f891309ae2c5c43e80c70d4e14563558e4f09423514349448f96361afc30383e30f262d5c47c40ad962e08c412484db09a2009c15380ad0a2a15cc1ec43439636176c6c98d3112d2055c6be8d8b1b3e36d46068b17163221f465f81150d4630246c3894717de208426e85c31cb6002c36b836d0dd200f44928ead1dae3c6426c82230ece135c7948b2109b6194c62789770c0e15941fb8c0102c6036417e80f10686145424745e3835204922e8c5b10c7517366c3841a89b31364591435b962632a41ad45a38036006400e887a8b0f39f437b45759672176c58d43439ca2161c73186f713060d0a27fcb1b0d5213fa211c115060232fc2118ca889ff176c59c41a79e323ca45908b6318ae3ae43818729034d088e58b8b2309822c6443e8d3112d235146a68c091b26055c6c68d9f10ca002c36a8dbf181a0db426e8e5b09ae2c847a58b1d0aea24944978be1164a3dd445c8b1b1afa22646c38d9b128e2fbc4108e670dbe088c58b8b2516462c7445c832f857a0ae4145c33b0a09088e7238e4f161a1bdc2498c0101b2128476b89b902b20ef4165822305160cec1978b130552088430389d504a21da427f4575964600f459244ff84922bbc3c18b148977391c2e18e4f1cfa1bdc5fa44a19d5a391c250876b18ba1c02250ce470ed607cc62b8bcd1d721ca427f44298c0e0aca20dce5b1b26391c610441990c222fa1ffc861119106963d381a50f5d0a2e1458419143219ba1e1cb6b055107ce72d85c3175d06960d281f286eb2434487436985762e8219bc0050ff50c0e59183b115bd08566c3894683e7190410a81f3050d08664348b9c834f1c145458a0101b63ccc5328711179a1ffc38983031e85056616484aa81b3364c2ba40d5813a1a0a04fcbcd14c9010e1b48336807b2c5c02584c1163212ac44c803d162627ac021816d013e130458989eb0956226406a84c1163612ac16587a5065e128206ac6470a9e2c541fb80a10bd22fe204fcb1d0976038432b8b771556191c4e88c71162a0fdc03e85350bc5010e58b804b09822c6c01e8b130c0e2c6426b84ab11322c8426e84d9013e010c43980d516422b5c4398b1d09822c6c30389eb11320b24165833b01ba0cbc58a821908522efc5b3851881ab204c2f089ff0cca2c5447f88390a8e15e43b68b8a80872c6426e85c31cb634c44b48157162e012c2608d7d1b1621f401e8ca706021a8c6048d871b42173400586d51636251c580836d0dd2027c6df8bef1042399c73e86f7163a2c4c30389eb09ae12ac44c8f4b1642136c26884d91e323ab41ff8ed70c8e2c5412481a71632027c58e83ff007a2c4c58b804b0982135c255889913d613743238b15197e3b5c75685c31cb634c44b481571afa362c43e8ca706021a8c6048d871b42173400586d51636251c580836d0dd236fc5f788211cce39f437b8d930c0e3d2c7948f190cca03544e889f7140a056406c8a8d0002391c7278e630786207c40b80430286053c1ba40439d5a184473e8c571d721ca45458f190e061c147238b171636176c6be8d31008605442c480c70d4e2ce43588af880873ab47948b211e322dfc60a804287872c6c589860713d6) (ReplayFast.packedGroup 6 0x12aa1dbc67d076e18ec04383cf068d243e1fb83eb139900b60d98401005a09fa486c995133a2cc247cc8551355235e58a813307ca049a45dc58317dd227626883129127021c366860c910f0a0c5634261964213bc321826115462cc2426cb15135a09e402c82a685eb194c4ef82f48b1b2c6426b837d0b1a20ea149cb31090e2a24149483b96321d1c13f816b1349207e03088f4902f0ea40834813810a042202dc5f300b5203626083529007020c0844801963a200c41386388f9720b449a46eb9632137402f85ec84530f64114455b911a2b8216bc6eb12320b5a1bfcb1d0ab62132027c05d009e0dfa3e4c9fb069117c635e8b191a8a35342f847a99b0e368443247a5963620645ca478b9626181c4ed83ba8f0f08f43b682130c6d02f61c68097025a02f21a8c28306a101de03080768b070c0435e8d4d181236242c18c351635056659184c102b11d2e2da8a990e95037e1e480de8ed3396c082c82102091d8e4848aa88ea7164c15640c1962a04b4060474996e23cea2f1c163019d067e0cf8b16835706ac2f140fb81f603f40cc473184f21cac019472f85021d1a38fcb15197e244c35047139646135c16d47079c8e07ca1e7c3cf12511bde437878683ab2c6c2ff8b96839b355c6ac8b1903aa0732379c0a30d320482036c1a100da00ba36cc403138d18c658b84030e9a25ca265c873141a23d2114c4cb110d02c659287c7056e2c6c16082291132276405889cb10121b643b3863110a6235c42145d78e621cbc45f40b18f8e24b4495879d125e08a458d865510120afc16284dd0ece18c452985d710020cec3058b1504a2140c05880c315c60fc4377c13102661b8645782da8c6319843778661162a017c33386630f3a27bc318828f0dc11bbe1f98b148dd720fc48d82d688332a6420c46e1813a17ca340cb1313d616d431e44a38a7a2bf2248c45d050d122e24584910625024658a83a904fe0244251406f80de113a337c92518b518c642086808b5f09242d7407780ee0b0a2fac2510c61175e4168c4880132b44004405b80b609e21d0c5ff0b1d08a626e822909860b6a114cb25062220ec5738ae90f8e226415b83a104520a3c38e82a90db21b8458a805f1636195410f83f70fc613745aa85d7174a0b0c051817500ce24d429f85028baf1f1c15b83a1163620ec5738ae9113208a4147871d05521b643708b1509ba0b6c4ec876710122f041218259115e0a7c33785f50bfe175c57046e193b22c6c32d89f90cdd0e8626e8b2504521f1c15f82c516361d9c4048bc107422c6c59286ef06210e8658a805f0dd61b1a114c83b0f8e0adc4ec889915d22b9c2f9828d07421c7438d879d0cde0aa442986d90452231a1d0cb1b0f8e0b142f98b250742195415f876710122f043778b1500be0fcc4d6809d0dc11bbe3b38809164a20b42dc828a8dd7079c03385b904a20b0a370c8410dc119be58d876710121e744298183117e19bc46346e18b7209445d245ed84a617b22a1c54305411b6644c89d90a9d061645e81848d7f1bb463546b18df62aba355c6070b1d1aa60b7895f00ef01dc0db46a593d616d421941cd839a09fa340cc39024119be397867f18d6246c41f45eb940619842f546559626181c20846418ede2a82318c175058517c625085e98ae2302210fcb1500be094c10f45d38f522f3c3d5459f8cd2199c375459d8a7a1f4a12dca9904b5165e2978b2e84b72f8449682a90a7a096a1f8c52f07e1145640488930c6d12ee26485a089431a8c44e8b5e864720b4191448f962a06cc2ce4299964214c414c421f962a0fcc10f4453989a3cea217cd7d1b0e1a9458d43979016194c31b43959cb61ba43708e6f1ce2245c7338911103a1f241a1cdb116010bae32a8bc708dd001e0038b2284472b5c62841a7903a2d0a082ce67018d040e0a186ef10e9036658a824917b9031e75684ba815b2c4c3278c6280fb028c3bc4007962e130400340538b3e2c6a003cb1909b2088c26b8b25007a13141cb8b19164a12ac7a58f7509b2088c01e80070a2a2acc0ac8b1b09ae13742628f750a2a040c6548e47162e0f341658ac310c21d9c4978b2109b6134426c892517c227041de89b913860ebc7568b55072a014c41687d50f061d2432f878b119a08dc0828803101a2b3420e85d280a713742e18e5b1636176c6c98d3112d2055c6be8d8b1b3e36d400586d70dba1ba458b887d06021a8c6048d87128e2c0440e8e671cfa1bdc37e84d109b6052c26b8b15197e11cc0638dbd01b22fbc6a28e5103e61dac1c28c57179a3ae416f872907262f9a003c4c50956001c0ac842f1635001e592803d125e2c6426e84c509563d2c26c822316361d9c26b8b2109b6134476b89250b2e001c592803d124a2c6426e84c509b2088c58d8767125e135c59084db09a22c5c02482b9057a014c4168783140e197c11b845f15b2028c34a850d0f822f1408583e506f1014e58c8b17164a11cc489803d129a2c6426e85c31cb62c6c2ed8d931a6225a40ab8d7d1b16367c6da800b0dae36f4606836d0dd22c5c43e8cbf022a1a8c6048d87128e2fbc4108e671cfa1bdc592803d124a3ab476b8f7509ae014c58c84dd1cb62c6c2ed8d931a6225a40ab8d7d1b16367c6da800b0dae30341b686e9162e21f408a86a31812361c4a38bef1042399c73e86f700922c9401e89251d5a))) (q (q (ReplayFast.packedGroup 6 0x5e00b82c500e200543ae4bcf940e21bc44a88f48d2f0c0434b4bc9962e2c645e3cb230f192f1659184c90e25040e40586071586040a5ddc0ff054d1fae15c82bd0eb9005e00780170eb911a63db85791775119e16482cb0eb90fb602f83ed17490b363298c0a852315ec3f542098a7e08220b5c2cd08d2119c0b58290977f194c4ff897697772f544594bb9844628525b4cb69082d2d0e3b189090b622d0a5d7ca1516e12b1e58e8dbf158e2fba3aec33b18961d7410a4ba99a9a3022580c2a912e92a7e6068b01158e36f2217cb1b1afa10bc5f78a9f03c236f24a4c111138d09c615c82708ac307d43cf44e383c22522242cb130ac2121214ccb2109c60a625a2c9db16892e9e6cf8db4973b396c5cdc5c317fd2486592831112412b4e3ac8ad2972b276c5c9c6070d092e2e29f823682f305e40bb4b7f8efa0baa5bec1710ce52dde59283a3171e02225bac16303312cfe5ac8936861f16fc18749c590162cfa104c175041227125b8c9df15891e8e3d18b1696df05f447f4b6596460b0426a4b63901615720f8c82d0c3a07c25aecb170b6a18a2458c82d11611d460e38751162d24667ba891896b3018426c82c296af27345f189ca961b277c586490d921a3b0a014c02904f12d36516856c9327127c4c94b3f8c02080a4d5cb170f3a229654c86f108d5228e58a8051167d187e45288a30c3d158e0a2888117e6073229dc4bf0b41124658b871b1355087610e8ab8830b277c58b85b51012284420885cf0bf60614448853b117a061c3f88490830b277c58b85b51012287c3ce86ed0dce158c29e8184884322342104a77837e06823e2cc330b011e8e2da861e8c831f143d142ad928a35f43538301094210bc58d82ac8907190458d428984ea0a2223ec5190b4a0a0c53b845887432c6c40483a0859b0b3423e8483062505860b0827e922b146448a4941810a25025a1cbd31181108e180842313be32a2593ce630fa318443e88e708f8f0adc3e3407991320aec03c4b11979218a2586c53d1399198e062866313912bf658a8a0d06452be61548c0280830af402047d796261f3c40c860717721a0220cc5ad0831177608b853d0bb91f2e44c85dc81cf1f2c5cd893480e32c8c2f987d6805f01c401740e581ce03941a3498d8c2a26344c24af78f0608dc1578b5895e7105c416823695d72c8c571c5f309bd2b665908ad710e619aa569c88116fa0732568c08712d90bae1758b20958f078410acb1b1afa085255bc2350ae519ee303867a956b130c555c4d905b52aa63f283e2954f130c2a54aa180222c6254fcd930bb62d321bec53106220df2418cb2506320a2e592828a90271f9441844778792204a077c47701dd259629f847e8023004448bcb210f19237e02882a68fdf0b2c46f4107820e2c922bbc3f50aed1e3626087128023198c592801103c21d0c3c68b128c87134426d8b2e8abb2c6c3008964889f17cc2d0430f92120fe20c9c71305b61364321410785920b2c19d80c880232c943308653162a2c4c124849503ce07a40838011109a04c409984c10452155c2ae82da820f22e45928661162a194c589866304622bdc58d83110fde11cc000807b13de27942608b550a3208a42ab844f061e14bc16d84d1000e0c4c0c981068abb13442cb430f8ca62c4c000830f13ca27ba202c24906220fac2c188f6861f0c3c13d855d080a271a2aec27b0ab9215e4848856864302c41908b1692233a843ffcebb0e061c1438589170ffd1f4630887d1122239ba3cdca651795177638e879a87ff32a407b8ca681df09fc23a85dc81d303a4077834685b327ac2da8a9907fd02862db82d91189022e00382da809f2c5429a80a104a6022c091804f04fd2a7654484a8951f14fc2988adc95130b3c0034a798ca62ba45028976943f2c5c3ce861e858b2c8c16287d6941302c458b49738632037a409cb130752204c13f488f8bf6080a3d0c973118d165e293859683cb2c5c0b081bf033d078e0f181e50be51ab631c8b1904a2017c1614645911e1e82301c6450c0627ac35688118b6a2044342493787c60fe217cc2f91aae055c4b48d311a5e2dbc6ac476196322c5c0e387608613242c1844315862a24da47cc4c3153d1d4e3a98b1a8b070b2c56944a5894a160a45dc4a511751aa63548b188313062458b410382a6040a37bcc6b163517b650f86f68977287c47c448d8bda2c62191c32316290e5e1cb8b1c86430adc25d423b87b22822064cbf716490226592848d0a0501fe190807e806f00dc0758088817b021405e4081865607a40648080845308ec11447b18f621eba379c2510de5294e5298b1c873f0e7c760401d803a00640e64a278046007c0e641f583ea2c8a50ccb5d16290a4614883a893f710742a283f88af714fc2bd49f9963a20243b3863693ab0a742944515963a1e7428a49c3850a10ca4dcc8730f8122a61e383c1156917761408b66874f22a41f188a30b9d0e7e761839f074d0ce62ee8b1a866b0cd419c845693572c5c373846a933b1e4433a4719825a1c624cac3e312f30a1442149739752230a2eec6010bb9251e3308a07021d0eee405863b077616c4300877c92830e341a5478596461e1249dc27104f101fe041807e8fab20b455287d492532264323491b907e1d9c3bc49199d762faa48bcf431e662804545872887430e8458d467d8986) (ReplayFast.packedGroup 6 0x196c4ed82a9112a191a275cd930bb62e9a272c00b1b1a1b52246cd8d1b3e2192241cb15197e244c19f44759b26002c36b86d50bb635fc6c544718c562c5a22dcc2515ed0eae591850f0755115645784aa88a3164c2ba444393be194c5ab443f920a1b0c31944378c4a2c5a20ac41d16622a8c47f440d93de21c42cf4095812a115202dc80d00b5101e15b853a87df021c58741fd96362c5c40486ed0cfe07f433843e9904e246a1f3cb1702ba0d4c397819e87bb07941d443cf89861304578843287130e244f643ab8c861b8212cc24304b225221d2c24304b222ba1cec8c311820a144c7433589b615da198c6cb0d8a2112193c8810eb2211218ec3c90ac10c5e20e854511fd0a56501854e84430c4436c41d39d5a22120dbc60f178216e20c5c4c105b505ce26184bf118d057e0e98b2482b73a640a3c7171795038658d8989133d032e58980cb100503765b788f481b32c6c3028b9681ab2c4c2da85ce81931d9c4168782815f2c94192850c814f0c44592407596420a54203405d93d61d8a016ca991051004e44c82c105760f8c1fc8929148e02bc009802d014e00b444c82c105760f8c58c83f90192017458a802d015e226416082bb07c624a41fc8bd700ea059c55a87f481931e4c0b387f506f1029e58e80e1014e296c5528aa317ae2ad42ec87f5162e059c422828717a22c6c32480c90afa25444a9898a814f2c641f183f900c2197c1f380d880eb0a1c42c8649066226a419383eb01a9017601680af051a226416083e313aa24a41fc85bf0cbe17041438aa515462f5c42c864902be0a1c4d389a1057622644228805127a25444a98863090609f2016c255015e004c165831711320b041f18a4712520fe4030802d05960b24418815b028d00b658e80e102e600b42df865f050e296c5eb8aab0bb22c5c02e8087010600e458d8b13044216d440c825109ca1e9a02ec05d0792062a02ec447071e19241428833068d00b658c8b1d00260384165831709ae226416083f900c22c5412480dd081e00e401d807509da210405383ab07de111c16d805d115e0e940164147963207ec44c82c107c60fe40a382870b7e2c540b88167000602bc00982cb062e0a3458c84d713aa01840db801305960c5c14682bb11322ad42ec88c111860f3c1428b1b0d6209f442a8833066906de47f810b10de21cc52f827d0f3a0e74275862d013a0f9c29c846108b6058c1c081b7082a12f40e541fb962e1e320a3c0af00260b2c18b889905820aec1f189d51252051c434879314b62ad42ec8b1703f60a34427827d155e2c6a0fdc7a10c922c4c1c7808312a9062e1e78af51625056e44c82c107c60fe42de879302be0b0444c83f902aa056c15d8899156a230458d89b51365057e2ec8b16815f226416083e316320fe4030872b12be0944057815b0b8216f40b28b150f26092458e85d9162e09542dc86cc815f0324160815f17ae0aec1f188991252062c58c85d9162e2ad41ee82870c922aac25e84d707f20184395816f036e02bc52d86a912be0a3c52389d5071e2e8c12887a70f5e10dc051827d0cda0c744b7868307d20f8458d8b2f08e21ef40fd42558eda2d02064c76d019107ee28f840c8317057c44c82c116322aac25e84d707c60fe4030872b02de06dc0578a5b12be1aa41478a470316059c143884f04fa2e8c21b418b8582226415d8b1902be2aac25e84d707c60fe4030872b02de06dc0578ab514b6257c12886a9051e291c22882bb11320b0458c815f156a0f8c46083cf0fea0a142ec8aab097a135c1fc80610e5605bc0db80af14b61aa44af828f148e07ec0c5827d10aa110c001817110660c3419a41fb897a094418687a703f609543cc8111087e0d3a228cb1d02e622d43d38443031609f221bc25103161e9a19acb1700ae1b3423a862902c611420c5c0a30c36185c58a83eb04b2303a0afc89905820aec1f183f900c21cac4af82511632135c354828f148e1e4c47f865f15de059c085886f10e6297c58a8b1d04fa123412c83eb0eea1e9c051818b02be148c19a8a351472230a19ac33506f3130c38943358fea10dc46183cf050a0c34583896d069e14ac22d8387115e0cd20afc89905820f8c1fc806112be2bbc58e88ff14be21cc0858a4702be0de2315cb110c55291e52c8a5d11fd28ae42d8649071d0de644c82c10cbe2c541f583e307f22c6426b80610f3212344af876d04a21e9c0518b25064a14c41bc49fd90aa09f24eaca5514a223fa494ca4d148e23fa25cca070971124e0ab82f912d21af46a184931a5d140658c81bb0a0206e241dcb130c021042011c023003e006c26b883a91a32c743298a628ef72c4c329877a90671464592455f91a2157a08ecb17023a045c54c85ad143d1ade58c805f13f915ae58d88190ad50026552883315d2002231ac6b70c6911ae58b841f08d524365bf8b20903f07d45d042f380c20bcc20943ed962a0fb440f8ba489cf0aec49440a1850a02821f8c4e707e10e7e4ea839e8dc7243476046df8dbe1b8c5158e6692cf14c4581442f92ce32fc08a842e967f35f43d44967967e32a4180842f92ce30042174b3f962e22e444c8bd3058e2b1c4168bc916422c5c3b68b1b06222cfc0a1815308fe14fc5b98c26967f0c4458d880b140e1db45f08b7303f607fc5058339167e197a5f0cb23082e12c25e9c2c71632)) (q (ReplayFast.packedGroup 6 0x2e423f0c7950ff621a456e47a590161ccc3d347a392fe2b723bbc6530a32111c1b089ff015e25da1f7cb2507de2c8a399c9df0ca60944030808708121a1407680f90d1a0a9a1f7c3ef13be1e8c329880b0a320534399880b0e9a1ddc3d247338982094403081bb0fc2021c33a840902c61ccc0cf47e1911a14641288061088e0d1c14288c511aa27345a0847f00ce12ac1ac872b105a2f721f7cb2507de202c15980870f4d0fbe40583ef16491eb6405821d0562111c15380f90c7d1e9e1418519068d0fbe26682830a3216941f783468f4b0ac420447a3964a01841cb8653111a20b458a89df121e1e8a2d0c22b0b4207a40f385f28f470e8c4168b1504a208742ab8519029a1bcc4c3853f0f561d1c5c24799905e209c5d9467996361d9c3de867e8c6f27841e489d285c72c6c56182b305c618dc33c404b809612a23bac13517291dc63608a490d921d223a9ceb90dfe3b3c3828a8b17b51d0e261888d097e10742ee472f9d421c6638b81471da20e4c36fc36517b51b6643780dc8d9b0d3c4e383491626021c4f9880b0c7d079658b84c103c91b16405888e8a27149c289850c8cf713ac6bf87a88ba72c942e9857b0cf62c6a35ec80b17251ade5b18b1a870309f450a887113350dee1bd8b8f07011ab658b84c103ca2452355cb13143a180431e4509962a0fac61b40d581aa1422113c9df084501ae58d8339047a202c113406980d601a40ce4225963a030c112433f92260cfc3168c0d06862a7c6de8d9b092a34bc1dd46a99d5a2f32353cc61114d1a8e34b86ae8ac31fe42b081b48d3f128459c420d962616dc4ef820c8d33078459e45f58f5a17d42e9469582c61bc428c8b3a8d232c5c54c87a28d072c8c39584fa8ce32c8c5db466d962a04bc46f430186022d7c6a286968cb32c6c2ed8b0a8c8f203c5c44637847a2dd2316cc090ae204522a8c36f0aa118ae45385710941173658d8d7d0bb617322d6c61b0f11118e58c82490d6d10ce2318b1c85ab0a1416a85ad086518963568a570c71118e3ce88d082df05bc2318c0704f10dd61ba87fa8c3321844ec88c684b7218412d460f93fe24cc4c245f193fe24cc4e445ed9636181c56187a48bbb16d44ef88c0861b0c344ab814d00aa09fa04ccb3700de02622cfcd9b0685139e51b8a3b08650cb65918785152a0cb4273407980f2164e591857d856e1e1208ac11516be15de6a28c608a77129425c86d509d614ea234c7b908d10cfe28f833e8ac339fc5b0455f9cfe315a29cce7d18ad14ae41086de89cb208473444e3903a1b7a17cc2f91b1512ee17c8d8c80170be4005415782ae362a25cc1571b1912960ab800a8943251435343bb928a3622180c3010d4509de18086bc822b0454351426b87762c4a134ca99097506160c28b12819709ac1348277083a22344214015802a032a246c4a50ea511d63558b1a887f279c21f43cf897e0f3a1e5c18b16450b361668b1c8667138c58e431d861a0c72179c9c51625093e38c8b12848f093c2bb4245957e186208dc11b0bb9085626c82f28047008c58c420d8abe2c4a0d6c6170eea196207ec88b0bd901e603c8d4505f101e603c80fd1b7a15820c6cd7d1b0d01e61638b1900f2083459180fd035a01e410680fd178a2c840c683ca835b34bc2508115197e063459085c4831b2c945e085f1035a063454a832c831b20240c68538841b083410a85f0841b2c941068115197a0cca106c0fd041908565928115103e32f2106c6bd02ae36f46c9847515fe30342f8848c831b1d9c41685b9105a1d9c0648a07111a0b1c38d84a909b2197c5b4845f0f3a1a545e740fd843a2c6403c8b230fda2c9407e8b150f0a12fc3e382bd05721c4c254833b16421364044853f0a6a2bca07ec079164600fc592878505720cec25484d9097e1c4c59087c7031a34bc4b48157001635f46c586d50fda1f9c05385030a7e1d7c11b80fc835b04541808cbf1952277c25c40fd882e13ac65f81ad022a03f20c6cb19164a2c8c3c282bd05720cec1188495045632f408a86bd02ae002c6be8d8b0daa091427581ad01fb17c410a4079963203f40c68b25041a01e465483010d7a055c6c984750be2123410a81ac841b078410e8742831b01e465483010d7a055c69784a109ca03f4592818d06021af40ab8d2f0942363459f418d86da06b454f821516ed03f603c8ca9060217c46de807919520c040c640799566194c4ef8421041a34bc4b48157156601e45928cbf022a12842728d8d162a030c3298b1904922cfc1b681ad153e085411580fd12ee0fdc50c420d80f22c941068ab313be194c210420d962a32fc12381150d7a055c58c85f108ea12546c68b3f041912ee378877d10c22b0c51e44a3912211ee49884ba884722344a1420d953e0db203cc6531b7a2c9403c8a87197e04540c6c6bd02ae158203cc3cb058e202c2f88115197a01e40c684a3041a1dbc34f8b0d06670da4591420d88f61e74591820d0666108a251c18d101618dc31c871b0d3e2c8c1998b0c80f317c408a8cbd1016128c3b8876f144a2c8c03c8ba0894718e425186990fc1128e40586370c7214e438d869f09450f2e65f852a86670f2c19982bb0f3d06364058771031a18e434889df102115d61f589e88927124c6df856189ca363457f8c0d167d14ee6068afe8a7332f4295c1150be1147e08a86bc89db) (ReplayFast.packedGroup 6 0x1cc02789670a3e329c6c98d4d0bb61b5c60484bb09d61b7401a80bb01c6044c2e180ab067a0a9c3508bfd1b360d0c4788f4b1d5a3a6472384e3093e1bf47948b211cb62cb43fc8eb91d9e2a2c1c8855114ca074c3088e631c9e2c2c10e8dbc806b00dc0308653005227cc4e683f70d36202c128807301c203dc15280b7016a02e401a811f022e17ec17b863f0822146c2db872503321c840b18397043a261c0bc8674806b00dc0e180610ca600a44f989cd07ee2c945ab81bf0d36209c405825100e6038458a896704ca268c031874d026e0a1459089cd16ae00d447688e513ee11943d0884305ee171c2e583fb0b920c5410782eb090e095c47c4179866e1d1a09bc8271642099434d880b06921b34059808702aa16dc2da820305ee066412085cb02c6172433a83150f2a1e44107886f04c102ce40583490d9a021c2db85b5033202ca07bc1c1038a0266592859708fd00de01b8b2280e703dc5dd4037805200dc32983c9078e0ecc1d783ad00c2094420084d109b606ec4168b1517ba0a9c09b8120806f018c723806104a210f444685c3080213640dd81751cb613c42598e9910fa194c6a2800b1dae01cc01b8ead02f21f9c7a58dbd164a3dd461d8d930bb620b436b8cbf085a147c3748d4d093e302437e84bb09d63034596847f0a0a1fe45478eb9119e3b3c545839101b629940e986111cc6393c04c842e82f3194c030825109e206ec0ba840109b225dc4728add12c901ce0308251087a29e476b80631c8e170c2788b210802136472d84b31d3221f46a2800b1e3201cc57387e71e9636f47ba847f187614fc6c98af30bb6209c36b8cbf085a147c3748d4d093e302425d84eb181a2cb43fc86ff0e0a023c3088e6302ef393c632818c80e73c640308251087a29e476b80631c8e22342e184f11e522c8472d802913e612cc74c887d0ca63514005842112ee00d45ab8cbf13ee3ab428f8d4d181212ec36a8b251eea30ec28284eb153e209c36e84e3165a127c3fc86fd1d721c147678a8b14023d2c0394137964a11fc282852706e6019c3ab8bdf041a1cc2070c1690ba1026654c85dc811f22347948b211d323a8475d87290ffe2a2c79d8f3d08a6036c5408a65062e21cc0e940739c8e154440d8a650e92074c3088e631c9e10bc54d85dc80c700a41688784806f2c8443987a316e100d646588d5139900ae282847f162a14643c28a8d0fc2027402287c906b20482014c2511016018401587e7164636f459289df006a391c014874d006e018c291882d108e0ce404c8747000a0a1c0be85b10e660d34142888d1189018e030825100561f9c6de80351c8e00a401b874d10160d2c1a780870e660a140b38063111a2364034c7a11569018e03187910565018e02a80870f4a0aca02acb25009b14c428640378e9a06fc0e189df16463dd45928f4b0ca63514005880b1e3214640a684c112421f6c23f8c3b122a111c15882db09561d1c5908f291cb614fc6c98ca7082205fc26c81450bb6013402a85c315e61b5c69882c70b020a9c0918cbf085a0eec25d83bd06e23b5c17f4029964a1464030825100562c8c21e81bb0802136427887e716422c8c128880b00c2130423f8c3b0a0a12ac29f806715e600a439980390b6e16d40f6806902f207ba014c44712da0d641af827b024201140144035964a00d43a68040806b094403081bb164a2c8c3d385050f0a019c3f0402b964a194c405802b037e066a015c51900562c8a018c9890ce900ae1f7816700c2094427881bb02ea06cc26c802b0b6e16d432987a5105a202c4ef8137098205340188069131209fc2b6867500e60ac2018c4d9098206742258347010e11bc323402b80c2094421e888d1016194c4ef8137037613c41f785b50b6e3c64260814d034201a40ce827f00c620b458a8c33121e00c40de817702f6023c039834b020200dc01a802a80633a6472d80310b86391c6a2800b07de16d416384bb0daa16dc6be87a90dba1ba424f84b30bb6361c43e8d31105a32fc630850706862cb43fc86ff1312018412884f11e522c844058b8901c215b4043867715b61e5c3bb8ca71b263ab424686931e963dd475c8e4f18be1c1c397407384a201840dd84f107de00c42da85b709820674031806902ee05ec185816702aa0bdc2e58591162a06cc268843d02ea194c4058387061201cc618813d05e6080c36280870f0215ec3bb86210f5506f60ff8b3c826f0e3409b834a8367202c329825100c210040d9819a8133145c0e081c5162a026457d8597066904de043825100c22504026805504061a3409b419b8e9a070c4ef825100c2111c1588519122a053410187470d1a1ad40268137962a048c446890e81332c5404b813707ca048a018c0310e9a0104592408d8f221e92020c2830a320d3a018cb23164a0944030840109a213640dd817509e213241f781670b6e194c40587a7010e010439a8069131206740cd831b0cea018c08087a5010e2c841288061050605341a78057166e02641c587e105c2080c018868d037a0a9c608803709361274046404180c201041cb446f945a28cc5d1846f11ca25da3f0c3b1007214123d2c7e1164101061418519043a11fc1a7804106ba0a0c138828a87df2c941f787a50a321fb2342c9df0ca6094403084090d0a1a3458a813501860a9a3f6c80b0e66277c1a38285111a))))) (q (q (q (ReplayFast.packedGroup 6 0x3da048c9ad012105e61eb80830f4d04de0b489df0c7502ee72780ba82432ff42b183ba823f2c8c3c2832e822f05c40b38628822732fc34e8cbc81ef29bc5388555104a0912071c8a9061902fe27881c312cd011e58b815d0082011c20140bb89ca158205ac9eb0d7900be03382c2805735f4453400b911a002a014ce991221002e592882d00520c440058d2f162e35144058cbf18c2045425d802b0b6a1ccc61d850509d62a7c04c880b0fc6011428c8b170b6a1ccc4ef8061016a00bc46e80e30a9500be3298b1715d22b9c4ef880b0fc601144908b21062230ec41380bb0b863a6469789690fce36f465f81150a76391c271849f1e5211fc29f8f190b6a3dd458a82511cb62cb43fc80f71dae0fac4dd802f107602fc37682ab08d60ef437940f789661bfc72d85c31c8e2c547a587050ffe206c7508a010c222a2c7318ecf1c9e3ae46328ead05ba2ff44ff83711102048c5d286ab017d038e26185dc817f035455a879281771d2425386010d86204205ac18902e21d8c2618437050a2b5204cc78505a21e9a022c099162d00e6188851908fe14145468045007200d43e440ab96461f1a039c2bb078a1d1202bcb230b8900ae0148519162a0c440058b170ca6094440580610056277c2da890f0e6611fc61d89210a7e2c8401780e1081220ec2fd8057043a1bcc01a82ab132a1b3202bc5b513be194c1cb89b30e360bdc2e584330b2214dc1558621007b2854113402f80e62e941af8446805700a428c8b230ca60c440058b1704a2202c03082830d2a2acc25f84a909b2136c23f85050056019403382fd08b206ec01789f307aa27340e588e50f922a3c043899c805f0a0c28c83110082015c0a6835906be00bc091403586b20d7c090402993b6181c0058b170ca600a4346881080532c5432989db009e002c58b825100c21f3c2da8063054e03140148ae70fc6202c128860713b62c5c58a85b50ca620443e78063054e031453c8205007a2c8c4ed86070e261d0c57a8034807b00f45908b230c0e202c25f8785059e2aac23a8053173e1e543fd8791043100a640586070b6a1a1432980ab00520e5a04cc6f10d2100f658b842b03fa226c3618844806b2af438440298e3620d2005c88d105a029c04c800b13763b5c030880b0ca600a41fb8035136e351443e8cbf0a3e353460484bb16461f9c6de8ae715d2130416d84d913fe235447289f7187614ec01e406b964a14d44ed80a716463dd47a5860710160cb426088b90fb6140c2cd8e4703ea396c21785c317122cb42718ed70bc22c0472781c30b0e3ab45c68e630b02308a025c5310b1900f659184c10e262c8459287db11723d2c4138749007a218416c848700960bac51487a0807b3ca42608f751e321734303880b059e02e45cf87950f721e443db84790cd5002e58a809916462c94014825100c2130445c871305b62c8400583eb17ba27041de872b054e1bcc4c3828f02ba018c17781550b6e16d413e803d033a17e43a385190129002e04c8b230fb6130416d84d90e263ca459088b91a8a002c43e8cbf0a3e353460484bb0daa1f9c6de8ae715d2194c01489db009e094403080b516461f6c3298b451dae13043898f2916422c547a589db0c0e202c2d580ad172a018c15380bf01762c8c2608b2505b613643898b210fb622e43038a8d059e0ae40ae8a6903ee01ac3c940bb9c8e30b421680bb1586139c43a40bb8bb63dd43038f191afa1c246c3859b157a154c20d40b58ca6276c5a28ed7164613046a28cbf0a3e353460484bb0fce36f47a587e315ce2ba4027800b1602176c41389e51e3202d43dc80b9017634c46308bfd01c60e643a440e38daa391c2168f75083630ea05dc1510c0e202c2da88110dce10ac361879910e902e61678052816b181c4058a7d0f250266053882d164a2c8c329802913b6013c30380ab05ee146c3928b15121e018404c825117ba2c5432984c109560ef439582a7051e057403185b70b6a1c840cc87871571026626086530052276c4e68607015623944fb80988157202c0b285ab0d0a0e5a04cc2db09b21c4c590865313b627341328b15121e013c303880b00c220d441386fb01321c4c59086fb05b613640ee81d708da064c2bd878e81330e5c1d1821d0de6174c3ca87fb185219ac29281d915821832031c9db0ca6202c3ba877a809f05a40b386bc806f135c2574035962a094404b8ba50baa1ad43c54029814e00a401a8037038207141e383c1013100d64468b23105a194c0148037006a24843f38dbd0fc6018c4f9825100c201cc027880b0ca60384590825100c202ac1b8847e815730ec05c404f9c8e3514005887d197e147c6a68c0909761b54216880b13e60184128807301c22c547a58b251dae071c0df81c30966013c7568f2916423dd45928e47038e070c2598e9907e6396c2e186e9093e1bf461d84eb181a2cb42c080ab0a09013e02784eb181a3ab474c8e4709c6127c37e880b01c2170c05a40b995ae2c5432984c10fb611fc555837713fe2dc4091898105561e4c05bca1d05e502d67568f2916423d2c7ba8b251d321f6c2c085051cb62cb4055c7f91d723b3c545839101b6206c5328a0103a63c643088e631c9e10bc378874a806b3dd459280631c8e3b5c01b81c5037e070c01489f3096621f43298d45001609440308b57139a0fdc34d8b15197e) (q (ReplayFast.packedGroup 6 0x26ec0b281dd01c21c8439287270a36189c17b86d9144503fe01c8b23111a2c5c12b8b210ece002c29f8237156620f428c880b00c2277c03689bf01c103b62a6825716421d9c005853f046e00e45598e47107a396c7a58b231b26176c65f851f094a1b5c28c8f190b860c442598e991e52202c03089df111a01b46de8639085a26ec7ba8b410dd2351424f8d4d0c5a12e459f8a9f165a1fe437f80e1162e34c4217887d096222e46308e4f077a0ebc6be8e63029a229c3088b391d421c1c75d8729028e1c641b283931e763cf406d856909320b7c2c487150b320b742848ca681c3202c071816901c21d8c40883c9050a2b42071c76702fa054457a8aab0f2501b644689df162a0fac28c8767062208741248841054e00d4051877900da15e458b85b5108602ce14286cc80db146429f852f0a4e24d40ba81bb037e070c07140398166002c12b876716460c44590806d007202de23f84c10a7e2aac2a58af2807300e4047c00b04ae1d9c591888d13be0c44590880b00da1304555847f0a7e08dc047888d13be03b45a1408f811e2f945148a31145a22e40b38151120621a45158241116502ce00582570ece2c8c44689df06222c8401c847f0b7e032429f81c7184e02865798af51555023e405855d170501b644689df0ece202c58b85b515321bc408b847f0a7e08dc0be885b1206232201cc2571b26176c65f851f094a1b5c0058767164622344ef8a791dae170c18884b31d323ca4590880b00c23c6403680a110fa13045558f750a0a11fc5aa853f0a5e3d2c3ed88b900720b6c72d8e4709a2023c5908767001608dc58a880b00c2087412482a704fe038405b82870f2600141fb8841130e028c3a381fd1269023e6de86390b7210b4573816503ba1ba46a28baf093e353475686fd18121c1425c8b3f153e05ec3fc8eb91d9e2a2c500881b1e763cf4229808e814301b428c8f1904ae364c2ed8cbf0a3e129436b800b0ece2c8c44689df14f23b5c2e1831109663a647948b211016018458b8d2f0b6a04547a5812300723dd4282847f09722cfc54f8e5b1c8e10ac29f836d165a138c11b85870ff203fc37f86390b721c14573816503ba2ebc7568eb91d9e2a2c500881b1e763cf451f808f9482290c54083170f6a1eba036cb231e32095c6c985db197e147c25286d700161d9c53c8ed70b860c442598e991e522c84405806100da2c8c78c82571b26176c65f851f094a1b5c005876714f23b5c2e1831109663a647948b21101601842bd82371eea099443e84c1155635f40ab84eb011e002c12b876716462c8413284c115560c44446847f0a5e2d54282857b046e146458a89df1016018410e824904260a9c2d082db09a209fc07080b7034a09ac14381fd07ee001450d408f9b7a18e42dc8c0d1e961f6c01c8ae706da396c7238d450dd22cb46a6849f0ff2302437f8d870e0a31947278e630c2200a4047845304e61b043da8ab10ce62b240b8872d0b161d82036c1ff10fa13045558f750a0a11fc29f82371afa063c0ab83e309d60a9429f84c10a322c5400582570ece22344ef831100c208741248213054e00d42d080b3050a0a0c14080a10ec6210c036819304d50a966de8639181a3d2c3ed803915ce0db472d8e471a8a1ba45968d4d093e1fe460486ff1b0e1c146328e4f1cc61844014808f14921dc43da8b7c83ff146478c82571b26176c65f851f094a1b5c005876716463b5c2e1831109663a647948b211016018458b8d2f0d6204547a581230972396c2758f750a0a11fc01c8a9f0a7e391c1b68237165a138c07f85870ff236f42dc86ff02ca35143828baf18c23ab475c8ecf1516280406d881b14ca3cec79e81d3092e2a0c3088ad303fe398a13fc229173109ae5908767046e06943c981fd052e02dc1c4874684cb0c44591847f0a0a3dd412b8b210ece002c2bd82370a323c646c985db197e147c25286d71dae170c2598e991016018458b8d2f0d6204547a58039024612e459f8e471cb62a7c36e8b2d09c6161c3fc86ff0e0a35f46c380ff1b7a16e463281651c9e2ebc7318ead0c223ae40e98ecf151626ba07fcb170b6a2c5444689df1016087412482a7006a1eb436680ff050a06141d388c484c3141c32c425786222caa0e0cb1507d607020e3cb210016101c10181c682fb1fec14387790c02068c4084123962a0fcc4ef800b09ba0c44590880b00c2146420384df0fb6152c44c8b17098612dc25e8af50b6a05f445f87fb050a1de436680a3070e0e2c1d283f1174a048c5ef8a10848714d422681e309bd0906168804080d32384034403385961fbc01985b7044f277c31f421982da2eda106cad7046d080e5c5847e83ff2ff463341fd80c22e120f5c1eb187907be26c84dd11fd07b649880fc82fb05f45ea41d993be2c5c4d5849110aa16720e3cb2313be13742a587db09be130c58b88990bba2bd452241c5814e30ea0e0cb1504a621da0dec6f90f6506261dd857117f9059e3fd8188826f00ac59c40f98f0a2a3415c82bd06561d7a076c1670622194c4058519050611fc09b86cd07ae0d641af87a701da03e45394039962a0c4425f85050f0a2d5425485a500ca1f8401c87a704860f441ea86428367176c1a1400b8ece002a0cdc2c10fb103de07b826a83270fdc4c3418d850a0a0c3d041898ade0a1a0bdcb2d10961fac72340f7840a) (ReplayFast.packedGroup 6 0x1c0c5458391178e036c532815b03461c1a0cec16f00c219bc5898b17034a2c8a0b7ce5b157232fc6548b1304ee120c31684b909d62a7c217884b094a1b541b6852b162e34c42ed8d93162a244c7a58b2300c23ab42e18587033a031401c836907d60c947238e4f1cc618442af8eb90e061ca40b78b231626067458b8061034905be74c8885096623dc1c982c907220cec6be8dbd09422ce4383871505be0dbc0d98a7b01822c5426b853106fa05bc3a389a4836736f42598ead10fa2c4c58a8913197e32a45908f2b1e661c442448d45056906962608325162a03145918b17079a2d541e5800709a2136c2258b990352067a0cece5b157232fc6548b1304ee120c31684b909d62a7c217884b094a1b541b6852b0b86161c7568f4b1dae069476b8e5b157232fc6548b1304ee120c31684b909d62a7c217884b094a1b541b6852b0b86161c7568b1710fa34c42ed8d93162a244c7a58f75178e067458b88b9153906767238e4f1cc618442af8eb90e061ca454583911a8a036c0b3819c834b3a6425987f90dfa3ae47678a8b0722068c7238e4f1cc618440b841a386222c8c58b84c907ae22e40f28099008e1f820ceca650e0e1aa20c9c6a914c9063e4ee824482e33dd40e98a651242036a0b3cd7d0d25012618883d70092133402085a30c61059625c8b3f153d058659c8706829b133c11d414783e2204a0a0ca8b1eea2f6a09ac5ff0f1d024e49387fb105a1d9c0648779121a185c04940e197fa0382091c78904d103fe3b386150f7217d2076c9e10689038e6c988a701c3351435040a1942a0282004c0090cc22ee4416861d15ae108c57989dd13ae2a8c48d40df924a0a5206bc6b1070102e66be8b7a811f199c2f8406b99522c4c4898d930559013e16080de80730b2c3b240338622247c006c653164a02e4019803913d62eb428e8b21001a032400587671646013c303880b156620f406b876713d6013c303880b102201ac04740d7962e22e425888990f262bdc0a9857b0e1102e6446800d0066170401c84ed13d62eb428e8b210192002c3b38b23009e181c405806d01722eb43b3881100d6038a05ccb1709822aac3c98af702a61b942bd887480d71a2422f4033962a01ac1f5800d0ece00e44f5804f0c0e2c840058ab30066204405c81a30efd02e658a876713d6181c3e78811018a04d44468a7301722112019cb2300d60c9458a800b001a1d9c01c89eb009e181c4058061162e0f2c01981590962035c1928b15015a11cc2d7833b0bde08b4119850f0282190a06bc5b902ca0bdc28d87250e4207740eb81db0c1a15ec0d240b98146117a035c00b001a1d9c591803913d6013c3038b21101601ac0a7829702a21ee40be8779162e068c26080b505b616dc00380310bbe157437b87470a46058c04a406b8072002c0068767164601b47ba866f1dae176c6c98cbf0a3e129436b8f4b13d6013c7948b211016129c06b887d1172130416d8aab00d62c8c06b84c100161d9c45c888d162a00e44f5804f0c0e202c03085b51022018c05685b902ca1c6c39b82f71602171c46a89f709d2177436787b5017101ae6988007022a0b3c25c8e4709d61b740708b23098200e4005800d00da223458a89eb009e181c590880b00c2092410e80ad00c605542db806b0ece117c53e80a312722c02035c2870f2600141fb83dd130e17bc3a3806a81c336f42dc81651a8a0bdc630851b17fa1c9420d87211e3228840ed810312c1035e590803913d6013c253800b001a1d9c591806d1eea22343378ed7197e147c58a8f4b0bb6181c794880b00c22c5c69785b51022045403184b9015a36f42dc853b1a8a059438d8c6105ee2c042e388d513ee13a416c86cf1e321d543da8bfd083612fc3c280b8815b2c54124821d054d01b659187db141101ae0ce813d02c100365928b23007227ac027806b00da0c94303880b1566166c3b381f7011e2c5c10c8159001a3062047c9eb0b6a180c5a8884510b20f3c262406d80d62c8c01c8061162a070403480d70f9e086458b406b8072181c005880b00d617045d68b7916021dbc29a83a3141618340eb85b880d701ac01c806112d60fdc405800b0c0e029c29a806d14161d9c2dc860d02ca075c580406b807222344f5804f0c0e3ca4590880b194e02b43e78b5b0bde09dc58b8d31094a21f418084b90daa023c4a58bad0d1e2c046a28cbd0ede0eec5a38bfb03660db4035408f807227ac2f787cf015a329c3378a791dae2c8c2e1804f1e522c84005880b011e1db459e408f84ee1294698830109721b5458b887d1eea3d2c3ed816d1cb635f407c8d870f52391c36e86e900da36f431c85b9181a2b9c6228d4505ee1a5c28d85070e4a19643908769171a3c62036c3a3014d01a62ba8b1480732c943298069156600e2034c08f0b7e01b4590825701921df407083e3050e21a4515885b001600e45d68b230622146441e806911fe131422283cf13e60d3a070c00b04ae2c843b383110405023e036808e80533dd401440a18bee09f2036c31108fe2c8c00582570ece01b42df8b21007214fc613883d014101a65d685c1154a2a8c47084b100d22ad4555821b109e124457a830704fa27c430b891a81431d9c4ef888d014101b62a68b230016095c3b380ff098213145908039096214fc11b80ed156620f428c880b00c2277c03686390b72))) (q (q (ReplayFast.packedGroup 6 0x17ec143827d08921be410584ee837f2c5c3ed40ff91021d6407f41b5962e08c41888519071221ea0d1cead034506b61c8817083471ca40ca8eb883433ab437e84b2832f0dac31541958a7206d42af41838042007c00c8b13018a11da0b9ccd50d96334a0a9c1531e8505be29580a9093e1d4a0adc10f0cd22c020aac3e3166a0a1a0a9cc3317b104f67568ea10e521a1a091cb1500a204f40564035962a100c0288034823320240a181530d7d045e6a286a28153396c42580a881df2c540628508817f2c7c2a480ef00a202fa076ce51173503ae4b680e901d60682055cd930bb6059a054c5c30ff10296623876881371104389401380262c92049c1371ca1004e009825680db2b0c40486f10742033c09140678bd20c02009c0130b7e2ae4490876d0026019c04d806d16262c841118a031646137447985c101262ee43c483db05b606b41888087088101de1888519088a12f423f852f1291019e00985bf00da004c4908b210192026c4168ab916262c843be8311164613743b6806111c623cc46e88eb0b8202ac1758789058a137c553828d0c2e0afc17682e904f21de422f833b00ce1fec4598077058628ac4f0838306f614bc279811904ba250405280a904bd01b6036809b802617044908b2101362c5c3b980ed15722c4c18885bf164203243be882d0eda11fc29f84f300d62bcc613844511d2236451589c681ff2b2c0e6403988fe0a6c01c40ed8cb6073c13e402b8bb6364c5fe8d9b188e00aa04dc01315722f1c59184c106222c843b6806b88fe2aac01cc53f15e500a676b802880272ae40098b730a99008e6548b131a8a1c7a009cab900c2004c01180390fb6004a01ccb1710121bc454c811712422c846c985db1a5e2c8c58b80b1195209dc65f8b13090618b425c84eb094a1b5454f836d1c8e138c74c849f162a01ac72780bb10121bc408e877300722b5c59184dd01fe2854206876d058a152c26f8899057e11ec19d827d051a186c5098279055617d40438067050e1894435885b0a3211145738ae905ae0bc40b9899901d900e65898b15122632fc7a58b2319523ab418884b31d72013c37f8ecf1dae2a2c1c8817118be026c162833b1b7a35f434f4023964615f4009cab90eda2c4c00988090de2008c4ff8039111a2484590877310e62b5c23d89ef02b62c4c0118921157222344ff876d00c205520adc11d142a09f418883db0c36183c509838f010e111a0aac31116462c8456b8873098211fc16d8aab06ee0dc40f78bed174a1be41288aa8829b00e40118b1307ae0c4423f83610081047e0bc8a8c8073008c009880915721db4561892500722c4c58a8b2300460da43374039953222344ec886103061fa446685ba8047396c6548277197e2c4c241862d097213ac25286d515722a7c1b685db1b262c547a58b231d5a008c69780391d3212cc188814d00720c442598e991b262c4c58a8913197e32a413b84830c5a008c69783bb1b363ab472d84b909d6129436a8ab9153e0db42ed8f4b16460da476b8d7d0942311c2e1852b1096161c3fc86fd1d723b3c545839102e2184408f8e631b7a31ba0a6ce470b86138c59685870ff2351437e8eb900d63b3c7278e630c2222147508393072224847ba81711dae146406283eb07921e7c1c480c1059607340ad403980261bc44048ab90eda05345898b150046004c5918ab90eda0da402b8b21039e00e20a6c88d037d00e63b989ef15861bc440485df102a0e8433f889504fa1eec0aa85bd143e1bdc3be8a91152e217c4348545021e2ba441f837513421922011cead0026396c6548277197e2c4c241862d097213ac25286d515722a7c1b685db162a244c7a58b2300c221f40a680c500720da41f583251c8e22342e184e3165a161c0e08e99096623dc3fc86fd0592119c75c833b1afa393c7678dbd01c62ce459381f3110a1c541c982df0722008c53d414d802632a413b8cbf1626120c31684b909d6129436a8ab9153e0db458a8ed702de06545898ab9162a004c0b78b2300c213240a681a2832b3ab472d85c30dd23a6424f84b30dfa391c59687f91d723b3c545839106222c8c58a8f4b00c235f46c381710c221304114847f16aa398c16d852f1c9e13441898c65015a36f2011cb2316261c4c1be8023032e065440b41c18de220243b681bf93b221840ce41a387ae0c4458a8b230a320a0c23f804105b60d641af84d104b22e920b7c88d0de220243b689d910c205bc4308057033b2b94421416f96421dcc0b7884304b623544ba416f964600fc59180571642073c3b984c90de220243b683a10cfe09f43ce85bd15be2aac15c808d067606da009ce5b195209dc65f8b13090618b425c84eb094a1b5455c8a9f06da176c6c98b1512263d2c591876d00c22c5c698842f10fa14ac425816f13fe170c2c3819d1d321fe40d180c5007206fc7ba8d4502ce394473186111d423aec394870302b62b5c59184fb09ae0ed407f81a5002506fe58b81b39646245a0adcca916262c544898cbf02ce0c641e48e991cb60da4259879f1c8e1c1c164815b067635f41c98dbd0722036c2cc82de834b083437982aa8347396c55c8cbf19522c4c13b84830c5a12e42758a9f085e212c2e1819d1d321fe425286d506da14ac2c38b1710fa34c42ed8d93162a244c7a58ed71eea35140b38e511cc618447508ebb0e52) (ReplayFast.packedGroup 6 0x2de592831118761d9c05b404986222c5458b84c103ca14641c483dd109a09ec11085a3038619b407980ea806f2c9401b831109663a640908ed71a6232fc08a8b1512d22c8c58b800b1b7a3ab40f28ab9045211fc61d842f02ca14bc29d852b0092127c72386fd1c9e02ec75c8ecf15160e447a587db173a05c2025ce51027900de01b8b23164a2c5c3c284a900962a2201bc1bf16462c5c2608f4b05b635145918b1709822aac72d8dbd1a6225a42528cbf022a12e436a8e47085a170c3748121111a176c76b800b162a244c43e8f751d5a31845fe8b47181a2cb42c3813f006e218456187671642202c006810300ba05542f1819f01f603c45764037995222ec0ae8e4f0342317c01b415d9afa114209fce5b1c8e2cb47ba8b251d5a3c646be85071616393c0d08b9d0e0a068c54580db14ca0c445e68c3b0e0e364c357413d8b862e7475685870a72068c75c8a8b0e021b7a024c51906222c5c02483d7050608e448a8949060a3152090cb2300162c541f580c5164a0c9458b84c1079a22e41e58b5509a2136c1898a73035602740cf815d0e5503f6150883e81672a2c0d6403783461c1c5a7400b8016006e590892080172c946de81c71a8a006c01b800a8133046c07e827c806f329c13b8d4d00ce2c4c0198311006e1dcc0ec85ed0822021c04c4037994e09dc25c8311187613ac606853b12423ca42598f7515ce2ba472d8b130ca63ab478c803712423ca4591831108fe14bc29f8b550ece30ec55c84b3111a2c4c32980331e963dd45738ae91cb63ab44dd8ab307f2391c484890512061954208883b0b52170c2718b2d188a0a1c74c80870bf6161c3fc829d055608dc37e8eb901461a2c1288205027a2c54310861107d6188c73188a309d2393c4ab86cf08ce0f0409f8454806f3b5c20880870c0e180474c8f4b162616a42e180990ee21ba472389928017048459181c70036195428c8b130622104444689a314f2021c0d884bf05061e9c1688b13082217ec44685b513be20ec329880b059a10cc01b84ad001621bc10784d911f60bac45583e3150a02cc5b3844883630484589865312ee223400d89a314f22c4c20885fb111a16d44ef865310161d9c400843310de083c10384f910862a6c1d388d3083a1be45668a7f14d904860e3801b0caa3a6428c84b316260c446538277094a35146a6806709721b5472d8653101636f47568255006622344fc86390e363d2c559825103b2391c78c84111076277c2d485c3085a1ba424f8f7517462d0405789210dfa13ac54f8f29150e20bc5968cbf0ff23ae40908b13156616d44ef8737117203541de83af053a00d415841219a5e1a5c0908c651c9e398c308813d14921dc454d818681f324ac28a404b82da03e2023c9e1121d006e0e38d451b7a012c5898033062212cc72d8ca704ee353403384b9162e21f4698869717fa2d1c25286d5181a0db42e186e916463ab428c84c11876141445c82db18ca05ec2c386fd03620a0c16982d1000e0d3c3d386310fc2006c02341b1862230ec2ed8767098201ac6c989211e963dd45738ae90b86329c34b8e5b1626194c4058ead1c8e393c73186110346075c1888c3b0bb6364c4908f4b1eea12cc44685c31626277c65386971376076c1fc870705ae06c45e683930722036c0fb82031e3210a474c41d79dae2a2c1c880db01ef29940ff8bcc81db3ab45a386d5181a0db4374849f165a1fe475c8701027a0b9c3088ed71cc607d463340bf9afa0982059c0f71625012e5898a8701662c8c7ba84b3038e396c65382771a8a353403384b9162e21f4698869717fa2d1c25286d51b7a30341b685c30dd2223458989df0ca6202c7568b15121e176c52982cd04a2012c7948f4b15663b5c4d180bf1626202c30383c3129a075c2b240bf9d32127c37e82571b2631940548eb91d9e2a2c1c8855114ca2214076813681672c4c54382571c8e2c5c43e8ca704ee35146a680671a621a5c5fe8dbd18ca393c25c8b47181a071c72d8b2d0b86398c30881a316462c5458989df111a194c48782cd04a2012c7948767101612cc75684a50daa0db437485870dfa14647a580b3168602fc05784b10a7e02342ae8b8314622d3205fcf751d5a3b5c54583910aa229944428b13111a268c4058607171a0f0a059cf4b16462c5c26085191c8e21f465382771a8a35340338d310d2e2ff46328e4f09722d1c6068e5b165a170c73186110346364c12885db1eea2c4c4ef888d0ca62c5448784b31d5a129436a836d0dd2161c37e83111e3202fc1b28f29016634c458b887d194e09dc6a6806709721a5c5fe8b47181a396c25286d506da170c3748c6509663ab47238b2d0b0e1bf47278e630c22068c1b28d930bb62c4c405860702fe07da059ce99110a0e4c0ee855080072c4c4058f3b1e7a00c424c80030b621d8c20180b284070b7c38a81ff826e1c1a018ca490f7200c2025c311163e012a0fbcf291e963dd465f8b151c8e12cc72d81db0e0e35f45e6839301b6280416f881b0f8a0e120eec2df0e2a076c3834031962e2c4c2c08a49038618042e785b70061076e34b8136838f071c59241d99626194c20889df023617ec4fe859c83a72c4c2088a990bf607620e3c1bf0fb62c8c188847f124214fc589865300661374405872309be0b6c44c87cb0986104441d89df0b6a12440c388bf117a)) (q (ReplayFast.packedGroup 6 0x3b3c62f80b280db00dc036801c816b3ab45ce81a3169d01b632e882d0ece20240db89d90cb6223438d827d10a6175c0ce401d997e008c6978037001601b46a28c611b7a391c2ed8d9312d2129436b842d022a12e42758c0d09c63a6424f8ead09661bf45928f750aae14bc05a8b2500da0c44005851907122c8c2ab852f197e008c6978037162a35146308dbd1c8e176c6c98969094a1b5c2168115097213ac60684e31d32127c75684b30dfa0fcc02780f71dae319472780bb1d723b3c54583911e9605c462f8d7d1672007445340b59cb6170c59687f91d723b3c04f8bfd017e393c5ce888507260e447a5820301b5027e18885190712007600e8a27010a0f6448a406d964600dc59080b1162a27646de8e470bb6364c0118d2f12d2129436b842d197e045425c800b12263ca47ba888d1a8a01b45748ae717823d2c09a8f19013e2c8c01b8b21016201b4573888d162a276457481351e323d2c65f80231a5e351463085c31b7a391c2ed8d9312d2129436b842d022a12e42758c0d09c6396c59685870016244c3b38f2910123dd475689bb1afa361c6328e4f03422e740d1836500fa206c5008393179a1c1c59c88a70c56355c6ac8755064e32a43ad85e70c0a10fc44d409f9dae027c00e87590b02173204fcc6116422c8c058888d0b86391c2ed8d9312d2129436b842d022a12e42758c0d09c6396c59685871e523dd47568bfd18ca106c72781a11e763cf42298b9d0e0a2a040d18a8b01b629945e68707016a057203ecb1507d603140608f3b1e7a2f6456d8497093219b43dc80ef04a201f2036c0371a8a2c8459180b1111a170c6de8e470bb6364c0118d2f12d2129436b842d197e045425c84eb181a138c72d8b2d0b0e002c58a89130ece3ca47ba8ead139e3d2c0368ed7027a02dc78c8ca90776319420d8e4f03423cec79e8b9d0e0a2a0c24b81a315a62a2c0ae85510e0e027a036cb1507d6002c06280c1164a0c9401b8b210ece2c8c05889cf1e9632fc0118d2f1a8a318444685c31b7a391c2ed8d9312d2129436b842d022a12e42758c0d09c6396c596858713b2244c7948f751d5a12cc55c88f70dfa119c6be8e4f173a068c07c8ca90c562ce43838bcd07260e442a882df070a00743ac8bd900da30ba07cc6d10ece2c84404800d0c0e194c60588070b6a20bc215889b04de27ea042c88d0622355c00e8a2715a607340e58221120602144f1897881ef0c4428c8389162a244c65f8bfd0312007451381cd122a0ffc06040b78ca61b6c07c85fc80472c8401180b71645008e59280f716462ae42598e990b8636f472385db1b2632fc28f84a50dae10b443e8ead1a8a3534604816509c6127c37e8f4b0fb622e472d817b0ff23ae4767813f01ee12cc75685c31d322c945918ab902421f6c72d8cbf0a3e176c43e80371a8a35346048165117205ec3fc8eb91d9e002c078831116aa155c2978b1509820b6c26883131e962f046de8e471b26129436b842d09c6127c37e8b2115561d9c7ba80c507d60ebc4dd89c108ce29cc72780a3013a0d7c5ce872b088e22141478087072618241c880db0236080c0198022824303dc2598ead1d3236f472385db1b2632fc28f84a50dae10b45928b23157221f401b8d451a9a30240b284e3093e1bf4188800b0a32155c2978b55098203c42e18b150ece3dd47a587db11720b6c72d817b09a21fe41898eb91d9e04fc25985c31d32396c65f851f10fa3534604816502f61fe475c8ecf1b7a391c25286d7085a138c24f86fd06222c544898f29164203141f5846714e6393c1af8b9d138e221414283930722154410186a1195204841cb413f9dae2a2c1c88171173a05da090c7370b0903de07b8b23006e2c8426084c513b22ba45738135164600dc59080f70b8636f472385db1b2632fc28f84a50dae10b40588e5b0dd221f46a28d4d181212e42758c0d165a161c75684b30dfa048476b8f190e0a04fa0c7c1190ece2024570813b02a218143dc86f706c61ce44e141358ece20243788a9915861dcc0e787dd0832186413e8375026904fe59080f702423b5c7238037164602c472d8dbd197e147c43e8d451a9a302425c84eb181a2cb47a58bc115ce2ba426084c50bb6364c25286d7085a002c58a89131e523dd47568d7d0b9a361c79d8f3d08a631945408e4f173a068c54580db14ca2f343838b3901c602d6654800d0b6a02d436089fa82432c8c592803709820b6c26d84d111722f045738ae91556131458a89d901621d9c404800b064a0f3406283eb13762d541898a7301460274095872b051e046c03082a71786094414f81b712361cd4215411b823625c2084ce4f173903de01b8767139e2c8c5928b2109822c5416d84db09a222e47a585c31b7a391c2ed8d93197e147c25286d7085a02c472d86e910fa35146a68c09097213ac6068b2d0b0e002c4898f291eea3ab4259831101e2146455c86fd16aa0c4c07b8b2305b6131458a89d90ece00dc00580c507d60f240e08a73035602743958353050a0d044218109120a241c2bc86070ca6302c3cc8b6c81ef3b5c090813d19523c6438f80e10e0a02fc7278b9d03462a2c2a880f6827b1dcc0e78af88243223432986db05ea24ac2964037806e040e59181fa81f72c54129804881e72b9c0c740f1898e08ea076c033002503ae5fe80ec806f2c8c58b80371642) (ReplayFast.packedGroup 6 0xc9c6c380c1114e141c5ec83430149018e0018005006a2c8c0588e5b001604646be8cbf0a3e055c275821d162a09243368809164a223436985db1b261b5c3b384bf098613044288e47004634bc36885c30dba0a5c0a88889022a1ba45ec86f70a462af4373850b02b6059450289f714c2014c0158f4b1dae2c947ba8f190ed23ca402a831080a732fc2bb4035806a12ac01a8b23164a2c541b489d900160c945aa80b1023209244468767043a041c2c182c905962c84109822f046a057c305852f0a4622241f1884305b60eac42984d111ae2e64051809d00c204ac39583f90f3a0a3c4de8bb0806b2c8c5928b1506d22764005832516aa0fac08c8249101222343b3821d098612f425b88510ab6054444486f70a461b9c28580af0426079c0f4852f0b06256c1898b990f3e028c1b9884d00b204ac49d800105aa09f2002c0030ece2c8c0058b25162e0794260806f00162c8c6be8d3112d2055c2758b170982000c1188b25111a1b4c2ed8d930dae1d9c10e8f19000a1f7c5748ae70e2622e43ed82db16423ca426c800700f600d450385670cfe058c0cf8b2900cd00d65928b17117201ec3ed8e5b1e9634c44b484c104623dd458a8cbf00a6125423981151dae10bc0b2803f1652170c425836d08721ba479d80c6800b000c4468005128e2c5c00582311646066c26088b90ece2c8c0058b25020e160c59082171556307c57940059646002c00181e5162e08c410e8b25111a0044029810f07ee301458a849503d2079c01a8b2500162c5c0018b23162a1304008823103ca223410e89db121e301400285b11646002c0f28b17046208746028b15092a07a426081e70492018c4268275011500d6654831100e600fc1d8803480e72c940058b23162e00440018b15092a07a426081e7089e3b5c78c81e50462168c5078ead0bb634c44b48cbf022a05942178e5b109635f40ab84eb0da6364c36b836d0a56087408783f70182170c2c386fd0e0a2f64489887d1c8e393c5ce81a3151601cc38380819a8a02aa039cf191eea2f3453280f51e522482037c1b512422ae418880811642079c10b8049089e01aa033c1a90e81014e58a8b170462079419283eb180a125412482310fde160c01ac2890675000e0018b1310161d9c0058b25043a194c44680530fce19544908557157214641888b21001a14fc0f3821703d208dc0388a8d13be16d441d83e301aa0fe442184c3140e0a1403780350d99014e0058b25111a2c4c0018d7d194e09dc0ab84eb0da6176c6c986d70ece35146a680671b0e366c1a1836d0caa24842ab8ab91642003429f81e703d201cc416823700e2281c0294073964a002c5918ab903d2085c0f382130aae2c4c4908f2909663a644058653012a2c5418885191626194c10e80730b06107c4ef85b50822161406a8087050a0a7401a8348812b3b5c04a8b151626194c591800b1eea087478c8ead076217cc723805113be16a42718eb9121e048c24f87011d9e025c5ec870515163d2c5ed4095806212aa029c2af07f100c625f84c309820612001c00b164635f4653827702ae13ac36985db1b261b5c69883011b0e366c1a1836d162e00442608b130ece2c947ba8f191d5a22340188e990966248455c851906222c8479481e703d210bc2278f4b060619c476b89df000605ba018cb2300162c5c6be8ca704ee055c27586d30bb6364c36b8d310602361c6cd834306da00442608b1310161d9c30389db02fe1c4c7a587db11720b6c5908f29000e00c403d8053164a23ba029ced71eea2c9478c8ab9050610bc2958768800b181c4058767000a1bdc38487fb02c6148c04a8052812f2c5404b8139024d02ce006801280f321a448182f080db2c5c58a816d00fe03ea028ce471cb6170c0d3404189b21374579400b8016248201bc325125e2d2a011c9d90ab500763ce81b680172c9412b801d164612fc5928b210ece002c203831100d5002e3b3801d164612fc5928b21006e20240058b15007e2234011831107ae0a0c2ab8695157214640bc80410f4e14fc1ae8087112609c433a8263080e09e43dc87b50af22aac0328b3b08fa2a640798a2d01da2e0c1fc8a0513ee150c2a2404b962a244c65f871f0c55008e5928b23003a0c84005888d0ece2c8401b88090aae1a5455c802317822b9402582d90b1e07540a68773129e0262011cb2516462ae42e1800b003a01e41908e5b0dd236f465f851f006e2c541b48d451a9a18b425c84eb181a223476b87671b262c844e7813d016e3c646548f4b0f0a1c7c0bd87eb0045012e28c828307ae0c4458a84bf110e16940328a8d01062ccc1a8812f00a20d640944023806e00745918b250d2a002c48987670bb63ca459088091eea36f46be86790cfe18ac05e87b916722b6c025401d964a095c00e882d0ece2c840368b25006e155c29f823701660abc297800b06223d2c2e18e5b09663a6406480231a5e25a425285db1c8e3ca47ba8dbd00d6281c446809f1a8a00e426183f90bba35342df80ed195230245248f190d2e12e407540b380da007459080231a5e02ca05fcb25002e142a059c00b164a00dc3b3882d111a25a46a28d4d1e9612cc74c8dbd1c8e176c6c984a50dae10b47568557157220f42a5853f0a5e3b5c2618237055e027c6be85dd181232a400b81650d2e14ac72780bb114e127c75c8b390dfa)))) (q (q (ReplayFast.packedGroup 6 0x60421b888d13fe2ba45e0811d01e6285456289d70c3e025c3a7824d1202219c436809c815b2b144eb861f012e1d3c3ad824d037624040ba88670ff60a1c30a851911ce1eaa055c5b909aa0874231824905da05d424783370f61029644689ff164a1ee40528907120a10742188acf05260a8a052c901049a10c433a856d035e2aec43c409d81420a1a04bc7670de2202441f8b31157615b204acb170b661efa045c88d000627fc5e08b1710121bc408e876700362b5c3b981ed10e62ebc50a80a104fa004c562861b11fa15e430f83e30fc606f203acb15122632fc0b3406b80ea09e2018ca03006101260018b15140600c4076403f92621452018cb150cc20c8a008c003164200344dc400b9b26176c2cf40038016000c34c8b248007006c0018b23001600fc009803100c60874592855715721464188853f0a4e14bc109821703ce07a44468011162e20243788071151a03cc08e804700922c54035831315d201cc4ec813480d7087429785270622146458a8405062604f403940498ece281c416830f184e240c1fc4047896e134416d40119646002c10e8b2500622ae40f381e9111a085c10985570a7e0c4428c8003007e004c3b384c10022113c0358b151556012414b80c1008e093c05e812d07ee1fc43f388db0c8201cc3c989e50b4e0aa2024c04900162c9455c81e703d20c0a024cb23001608740188b251572079c0f483110982113c3b3806b162a085c2ab852f0a4e1464031800300922b0c16d889d00e50126591800b00622c9455c81e703d2084c18884c1089e1d9c0358aab111a085c28c8003007e004c02488090de2224c54c80cf119a0f8c0aa85b3073901260f2887b00920a04045406f905a2bda01fc7670062002c0018b2515720c440f3888d012a2c8c0058b2500622ae40f381e9111a155c29f80030d6e03b4188892100de1d9c2608aab00d6277c58a803f108e28b45c34095962e17b408f89df153211a43e98a390ad500fe1f1815511f62d0c0858283076200fc49d406f80162c9455c806783ce07a403840319646002c0338b130ca600c42558b230016019c5898653006201bc040c713164101be591800b00ce22343b38b130ca600c40018b251242155c55c80330d6e14fc0f381e90be60ec455589df16862e0c0aa8a2d108d019e033800311722c5c55981d280cf2c8c00582c9059620c2031c4bd0a420f6455b40618502122c22b40538e3a0b92023cb150182011c1274039897e00d626180228007002c59280030d31001657085231111000e001800b164635f436985db1b261b5c3b38b251eea3c644468005006a20b47a58039000a00d45918b25006f02c408c80370e260b6c59084d9082d00e6490855715720c445908f290a7e14bc10981e7042e07a4064823700e2047c72d8e47140e027c187806b00720abc52484c30982160c2ee8d451a5e3b5c65482f90d2e25a418084eb17fa141c01581650dba0e540824037823220b43b384bf0986008c01b8291111100d60018b2300162c9410e8b15049202040058b2300062c545928035007e1e140334035800a04643b3803506f2008c444852300aa029a01ac003000a014c01a8ed71e962b9c574800b0fe61f9c5918d7d197e147c0ab84eb162a0924592888d0bb6364c10e806305b6134426d80951646002c5928b21000a02c4001888d00a61f9c3f98f4b006a3b5c0318aab1e5235f436985db1b261b5c65f851f02ae13ac72386dd1cb6170c37489d915ce2ba410e8b15049219b44898f751e32084c03089d910121d9c0c78bab15261cec61688150cfe2b9437b87bb107e210c4fd854502d2034c49f863280c334bc08a8d8702ca366c03783f701a624b404b8061006602b4654835b025a18ac5ec80a4812f20243b383f902361b9c57240958a16125411585111a5e212408a83e51b0e167c03740818aae2ae428c83110a4e14bc10981e703d201cc0988133115e0b6c268864307a615ca039c84d04f6271c1ac835f14e501be6c9800b164635f465f81151b0e366c7948b210da6176c36b851f02ae13ac72386dd0162396c2e186e913b2046410e8b15049219b448988090ece3dd478c80c117b21da462384a1195216d45ca8c2d08560e6c0be80a30d92246a031cf291642002c5918d7d0da6176c6c986d7197e147c0ab84eb1c8e1b740588e5b0b861ba44ec8119043a2c54124866d12261d9c5928f751e32130c2608851004634bc2c08151022a05f46c38ca906b6366c19f862b0149014e0018b151646014c01f806300162c942558067857222da029c0630e26002c5918d7d0da6176c6c986d7197e147c0ab84eb1c8e1b7400280b11cb6170c37489d900c6000c01a8ed7043a2c54124866d164a22343b38f751e323ca47a582db09a2136c029800b164602c45908f4b1e5235f436985db1b261b5c65f851f02ae13ac72386dd1cb6170c3748ed7043a2c54124866d12262c947ba8f1900ce00443298d2f19520d6c08a833f032e06245968d9b0b0e311c7278769034202d42c087070eb20202033c00b164602c47a58f2913b21b4476b821d162a09243368cbf0a3e20243b385db1afa2c947ba8f191396043c4878d45125624b450289f7018235343e18bd90c5a209c6c381651b361da4623804b1952181c2da842b1135014e28584950456148c2888d2f1092222408a805307ca) (q (ReplayFast.packedGroup 6 0x2c9418885db0036000c56b87671b262c540078b23197e147c4898013007a3b5c4048e99007e094412487e5013a36f407f871b0e3a351450a8f4b13ea2ea472384b90a7613ac60684e3093e005c1aa866713de14f40008e471b7a2b5c3f280ff1226147c6a28ba9059a32a40708c651c9e3a6425c84eb181a02ec29d84e3093e2b6c2ed8d93164a146478c809b0086043439a88c3073a0a14041805a808734bc27f8c5f09663a8437f8c590e0a2a2c06380b3008602b46be859505f63d0c38b80bc802f2c944fa8e470a3e2ea47a584dd1dae3a6478c8bc10a0a137c3ed8017113234bc05d8e4f13a235f463089df114e32a459c82fb18be3a8438b80b9151612cc37f8a670e0a03d201fc003162a003c02f847f162a0fcc1bb8ba4801f2c941888b2516562c94188800e807715c45d4400f964a11fc0018519001e09ec07e400f964a2c8c00d847f162a003c10e828b011d003e0018b251646006c4ff888d08fe1d9c58a803d007e3a6472d85c30bb632fc28f8d93016e000c0098b251646141444680651c8e36f421686e9093e3d2c6a2847f162a244c01e8ed71e322f0401d828f001e35f40ab84eb181a0144259852f013e1bfc5d487050eba393c5ce8ea118b22a2c06d8f1d14ce1c5c0f98b3901c632a40198053175d00ee5918b25008e000c282847f162a26b406f808300760d841b885270a5e111c539813107a5037e58a89ad164a2c8c00d847f04f2023e02c80de807f273c04780f70cca00fc33140f78a5e000c1bb852706e227fc4398b1501be29cc10a86ee81bf22343b3800313fe21cc58a83710a4e0ddc5d28a7304a204cc04d83a501932aac47f40658a322cec032811e812f2a2c06f407d815a0d5a027cd931b36176c58a8913197e311c6be862a80970154590403d964a14644048003063203e401e866116462e8c5a080c904aa143456b882d041207c402084a9107a105c0248b590b82085c00481050b7100f65928319007a2c541e4879e807b2c940098b23162a0c6402785c3000603e472d8ba30bb632fc28f8d93016e146428682551566391c7a588091d323c6416482cb106235f46de8157085a351427586e9181a127c02880fb0e361c74082803d1952012c03e8b2501ed01f679484b300fa1bfc04b403d8ca600f2082c88d136a1f8c04d8843050a03f61b089c681f72c8c16482cb10620ed44468873013a09445918b2506322c544ff85190a1a03145aa83770a5e29cc1f688d70262136437040f9964a2c8407bc319123d03d678e80da81e71bf43178705028103be05980ed9e8603b41ab40bd961202f2075c0b3151603ac1ab40ed8b2a02b2075c8230159037e58480da81bb2b844228ab501b9036e78c80bd11421654056835709a6035e38780c708763ca206ace5b0b861ba2067cecb05bd032e1b7870c818f280438640bd94023cd205ccebb1da102de25286d6816b129436a40b39eea1aca057cf750d7502b67ba86b881570c4428940a584da032a029c64f00a5028608c8b1a813b06dc58e409986020eea025ccbf0a3e120c3168d8718ca393c7318d930fa23514025404d95ae0692002c76702322764002804c80df2834187876715ae01ba035c857028d005626083c903060ea41f380150e55004e0098b228063391c084401380d6004c0018b150cc22bf2009c03100260c72018c0130006026404e8b150062004c04c8b64806302cc018409d858225cc59240998006006c4ff8099164a03b40018873082612c204cc00300362c940768b17111a21cc4ff8413154a1bc4404876707f224142bc809b104e02642b6409b95ae0834554409995762afc20a40979eea3a647508d7d1d76012c0b08718811719844168354811332a472d80b8802701ac044800300262c8c4ff888d10e61f040c54089802606ca03fc9d901bd01ae59280ec809327fc44689368027004c001888d011e2c5c40486f1023a006c3c480d68027004c58b8b23011613745928ae917822024378811d01e6000c3b38049105a187400d87730946028413e8a13048601fa022cb2508c60cec10480888027022c58a8b2309ba2ba45e08b1710121bc408e80f300061d9c03587730946028413e828d1426186c00987e300fe1bac5714013811601ac58b8809008a004c54c86f1030210dc08e80030ee6285456b876715d22f0407989ff111a07b44398ac50132028410f89d70c3e186c30782ab12020a1c126899707d22cc203fc00315ae1d9c02f8b2309ba2c5c54c86f110120aac2fa893505ae1eec3c08175134a01fc3be828710d6216c26f82f1147a226415b897d0496293c2a080fc80ff2c5c2d987f680d72c54591808b164a0b1404b86eb00fe01aa04bc003012e022c58b88090de2047438d8a15164a0a6459180b1000627fc1ed8b2516420b1426e831f15d6020c04d409796421d9c0458b1500be2c8c26e8bc1162e2a643788809000606040558b15164a2c5c404804516462a6437881811782022c3b38b21086e004c446800313fe0b1402f8ae901e60944413895f063e02b40018b171646022c58a8b2516420b1440480450026209c02f825112be025c18f8a990de206043b3843700ae137457480f3136202743dc8615014a25ec2fa409d936222343b38b1715d22a64079800311661edc37a8201155e259451787ab108625bc151841c812f2c5c4048a990de2) (ReplayFast.packedGroup 6 0x2a8c55a88c701e635144ee8ead006a00f201fcb1d1afa079c2ed8d931b7e30741bf81011a5e32a41808ac700623a8462c8a8b000a299c38b81170e0d00f630e87788077226400fc01b0022000458e8b23140e0c3c3b680150aae011c29f801f04a208fc57b80771555007e5918001163a155c29f80470a32006c0088a07061e1db41888015007608bc3e68225183a199413d89c701ca0e3c0e4826700f21ef46138837176a005c3d5828702ea07f428083f90902292c4838905035e0a8c00f403b963a155c297853f1242018c28c80ab140e0c3c3b683111292044403b83d304f6111c5558c1d010e2bdc11e808d056500e63638001163a00ba01bc76d0a7e0a6c57b402195ae008201ac7b70f72156472383110036000401182d7107e17744eb8ca91086230400c82850b662b1c4e384a706c200a2019c06306220f24395891d0066190c25a4033896e22bc1f083be804725a428f8d2f0ffa32f200fc3fd0565006601d8300802f1be4155876d01cd005658e81e11159004e057807c802300440008b15163a09240618b2307be20e426e81e915d500461888b2300022c543fe8b17002a004401980471e962c7412480c3084a103c11e889f0eda00744ec81e903ce223401c8dbf197e34bc08a8d7d1b0e31946c982350f9a2d54009872b006a136c26f40139dae00f472380011b7e32fc08a851f097235f43d48c0d162a124c06a8e5b109600640d08b1d0492227c3b6801d111a00dc78c80311c9e068c1b28ead0b86030c33689131516001400985db0276181444487b90bca005c5f840138046007c1bc84db1e52004a01ec84d02660c4c3218597048d00e64398ad7124a27fc01080dc806f036454c87dd116500d606183eb0e560efc25b84d10969005e6be8ea30e0e09ec4ae8b3906c60f3c00b4033962a000458e8249113e00be0f481e71519004e00980299096393c0d08e630e0a184438581a301d5004e0098b14804321cc4ff898c803b1edc5de40159642000458e8b150492030c59183df1072103c0f48235003a13f400a832902d6213200ec001163a2c5412480c31646103c11e88390eda2c8400887fd162e015429185df0292007200fc03905b500762e280350e2500662e18586801302cc53380088023000458e8b23162a030c41c81e90492103c11a83df0a320c4458a8557008e0044055852f0625005e65484a0802b0fd4270401389ea2f641f280c080232c5412480c300e611fa007c5dd06720f8a005c70b01dd002660b80ec800b3c6407a4001964a2c8c0048b17098200140018001111a01fc41e83cb178e056425584d916420b2c60c806e801300045918005006e000c446807f1745001600189ff000224944ba8009000a21cc03481f5042a137a004cb230006001443989ff162a0004492876715ae26340048b17111a19bc062883d09620f2c45c88ff042a0ed402683e280132c8c00189ff0002249400480b1000a21cc56b898d014222344ec887313fe0372004c00100062acc3374005800600043378b2501022c8427d83b900022c845e38b17111a2acc26180048003000458b87db164a095c00b800315ae1d9c0048b2300022c5c02083ca801300044468b23164a01b40048b25002a3b5c00b80030bb600046988969197e045425c84eb1b26004c05a8b1512262c5c59184c11e9621cc4ff8e5b10fa3a645738ae90e26223416d801103de32a41ad8099067e013c1b680d50152351424f80751ca2398c4c18ea10bb61d9c6c98f190b86026c48387e7104e36f437180890dfe316400c4009964a005400b800300022c8c58b84c11e9621cc4ff800f1e52032400184431d3200046988969197e045425c84eb016a2c544898ca90132002c1b680d5093e2c941ad8ed7162e000c00b887d00263c64485890918aa16040048dbd15422d5c18889e10d59006638b8705012d00565918001162e03c40098519162a07942608017000621cc4ff83cb0962031426d821508262234255803303de00541da801900c2049200cc767002e000c128809a802f2c84007c001020500266c98c650bb6024c0548b9d1d422462000c1c51646002426e80030002280c5928013007a14644048e991b261d9c2ed882d0c3a1c8c16287db0a96011c26f8e471a5e12f444c82bf12d202dc6a2800f0bb6364c009800900022c8c3ed8d2f12d202dc26e84df057e22643918e47058a3d2c001861d105a1d9c501803d10123a6478c8d45008a36f4045809d085a2b9c574871b0e3a28542a789d713be32a41808697097213ac60684e3093e006c48d826d08a629845fe8c651c9e02ec4908f2900521dac09b400f997a045425c84eb0dba003c2f5854f00362b9c57489d7123609b453083110aae14bc55c8b55017e0a2c0a58a9f0a5636f424f8016801f029c499893105160072004c001164a1464004831116a5002659285190622000c30e882d0ece223432e8a0311ce01ac025830f001221cc3ea8bb9184e2a8c57389851322246a000c00f043e000c4ff80030ece2c5459288090002007c00c8251049202741aa89cf0e36199c29e8a150c6e0c4443f401f8002000c3b38b23001e2c54592880900320944124809d0622137426f889917821c6c38e8a1511b621fa00ccb251646003c26e84df057e000458a805f00320c4426e802f0a090066010801f00322c5404880708003))) (q (q (ReplayFast.packedGroup 6 0x3c58b85dd00362ad4213400f93fe22341f18b2309820b6c26c88ff163221cc48b4009800a2ae458d876d162618043dc861500122c5c2da88190cea1b9c4ef89ff16d6006c31e8a1510e62b5c0e8898480132c8c0028009124a0084005cb21002d00265898ab9163601045928b1d03c200140a88589027614a430a87b9052e170c72d8dbf1c8e329c13b8d7d003e10b4374815709d6303459685870bb63a640288b1d03ce07a433889ff1646130416d8ed7117222647a581e11b2635f46df876d04ee2c646a2878d00322c847948ac710e62b5c3bc80310f821eac2bf8ea1022607f401b86a10c56070c59c8bd90e0e008a003c60112c5001602085c31cb636fc7238ca704ee2c7455c8b251afa007c21686e9163607840ab84eb181a2cb42c385db1b261db45898007162e34bc40c8301158e393c01881a1034600143db801d0dda15b474c831112423a845908f29007a0e447a5857b046e0aac5da8b15197e00cc00840059c8e010472d8dbf16362ae458e8b2503c2329c13b8d7d02ae13ac6068b2d000e34bc1808ac70062393c0d185c3003e10b4374858703422c4c58b85b51d5a176c6c981e703d2002478c8365001627ac3eb8cbf16463d2c4468c2d0b12128459c87071d46194475a800503263b5c395800f09f62c62007cf29112e035c05984b306ae033c05685951e863cec79e849715a635141c2400b9b7e2c6c55c8b1d164a078465382771afa055c2758c0d0082170c72d8e47003e10b43748b2d0b0e001c6978301158e06840188e4f0346002478c836516262c5c40c85b51d5a176c6c98e99096624847508b211e523ad401e889701ae3d2c00580b3019e0d5c4ef8715015a1c1c2ca8b391e86011479d8f3d00222a0c2428cbe80132c6c55c800716262c5c40c876d153222342c28a39001d001e02085c31cb636fc7238ca704ee2c7455c8b251afa007c21686e9163607840ab84eb181a2cb42c381e703d21db45898b231e96002430380070286053c50b842f16923c643388a491dae00a479480178f1a2c62003cb19163a2ae459281e703d219c476b8b2309820b6c45c889900123d2c02085c31cb636fc7238ca704ee35f400f842d0dd22c6c0f0815709d63034596858716261e345908f2900962264260860713d607843b68ac3002e001c03d833b004a011c171823d188611a2025cf19009e226458d8b130c0e27ac55c8b1d164a1db440c87d70f9e1a040258b150cae0134198824903220a9c534805900f60cea027c42f000e00a4142807b1e76017419d84390b02009439f4033945a00ca004c0411b7e2c6c55c8b1d164a078465382771afa055c2758c0d1d3201447a585c31cb6391c00f842d0dd22cb42c381e703d219c476b800900622b1c58c8d45003100462598f191d5a3a8475a803d000a225c06780d70e2a02cc3838357167202b42508595028a054a005c005182e0044005404b90321cf400740478982112c0cc404180822c8a004c047006a3a64750803d07223ab475a84b3160a001449080111e520022020cb2500961f6c020883d1631010658d8b13163a194c4ef8ab91632137400184df1132078c22182db16262c5c2da8b1b10162ae43b684c315ea01040c387fb03be11743f187b0809b195c329854680972c9455c81e703d201c458c40479d5a12cc3174045994e2c4c58a8cbd12961282009c5950025010e3b387b70df222c2020c8bd0b9e061c143403f95ae0aac2d68032807b3ab425984348077229458b40398e2e1e6a01bc4b318b100d625986fe80672c8453a8b8080471c5c004ca8b0dfe0e443858008803f055c05a401790c22a643524015986605cc1cf4011887629aa000c6c7000200540088b23162e2c7411883331172130416d800700f63074108833a802322340008015163a005c0008b1d0022005458b823100ce13da008c01100022c7400a8017819a0c4458b82310b46146455c833b04f603a453b82208023155c0008015162e2c74118833309ee006c008876d155a1e0c503853f0046176200ac00116462c7400a82c509ba137c15f88b6802b2ae4446801f0072000400d8011002a281c187876d002d008e187845b0cbd005e4ec85570a7e005c4ec86130c0a1ee4444878312ba25644158837014a18d45d94017908a005c5da8236803f1b1c01c85c30002008c59180151b26176c05b8dbf1c8e10b472d86e91d32127c2598b1d1afa055c2758c0d00a21bfc0f481e7062200d4446801b0022281c1878f4b09be22e428c80630712155c5aa84d909b6007c6978085006e00ec58e80d10f9a00ca01dcf191dae35143828ba9158e00c47508c59151600145338eb50e2e3ab438384cb1672044c35340358d8e2c8c0008b1d0076018c28c8f1900723a646df8015004635f40ab84eb181a01440f381e90e563b5c44c801b0022281c187876d0b86364c2ed80b71c8e10b472d86e9093e0c442598f4b0aae248429f852f1e5200d4117823f183a09ec4e3836103963ab40798f3d094e220c0ba8a4b0a0100d60008b1d03ce2c8c0f4803b0072155c297809f12423ca429f831116aa170c01180151b26176c05b8dbf1c8e10b472d86e91d32127c2598d7d02ae13ac60680510dfe1cac76b8f190e0a011c03185191132006c0088a07061e1db47a5894902220f4c142807b088e00fc1288783046e2bdc15784a7154a) (ReplayFast.packedGroup 4 0x240028041163620ec024400b9632006c4908b13000a2c6c0068009008221cc25889ff0825001e589800516360034004880b15721db4003804100122c4c00284c1096213145f6885d0df21adc1f14007962e00ec2da87730e3a00fc003888b1246192c2fd8226800f2c4c58b8a9916361bc42da8005164a1464188880b15721db4003802d0ca60f8c04a818d076d002658d800500062c62002cf4b16362ae458e8b2503c200243db814f0286001402085c31cb636fc7238ca704ee35f400f842d0dd2055c2758c0d165a161c2ed8d9303ce07a43b68b131632351400c8ac71c9e00c40ca800f16362ae458e8b2503c22c645918009000a079c0f4876d1626002c43986f915ae083415582510146187433889df111a27fc260878d05b62aac10a8ad9130227440698657047a21040fc836706e2282a005cb230015003e58b8d2f0b6a206444086ed003a1a5c2b68e99114e00d47508b39006e1c1c00888730df22b5c10684a7001e2c5c591872b0d06107c224866b0535003e76b8a8b00720e44065800f04a2148c58b86ed10322c8c58c84fb09ae1c4c2618b5d0ea206e42788461004e0c7c286400f9e52003a008cb170b6a3d2c5908f2b0e261a0c2618ed708922a2c01c8f3d0722032c007cc1701dd00260028041162600241f1888d13fe)) (q (ReplayFast.packedGroup 3 0x714591804116362c6455c8009000a1db4589801b15ae248400680171626002c58b85b51a5e2c6400d8921000e3c64794800915ae21cc0028b1b1e96003c0a1814f00861bb45248b15197e004402085c31c8e2c6c2ed8ca704ee364c05b8b191a8a006425c867b0dba2ae4592816509c6396c59685870d2e220401580311c9e065401a800916260014405876d05960b246be801d0676229c74c8dbd16723a8438380370e2e0d9438580131e86225c299864d002a1662007c00b16262c5c58c801b1242001458d800d001d005e5df8653111a27fc5b883f90af2026c3f18645175e260462040118cfa0a6c0f58470801f) (ReplayFast.packedGroup 2 0x396462c942054001963600040048b19163a003400580051646000c4ff888d097e001c4398aab11e900360028b1300ae0032005c5930009000658c800116490026592800880072c9458d8b1900062c74004c005157200ba003cb2316322c8426b84a9000b))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x404000800a00000804000000000000400002400a000000010040000000000, 0x4040000000000000000000000000000000028000000000000000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x404000800a00000804000000000000400002400a000000010040000000000, 0x4040000000000000000000000000000000028000000000000000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a00000804000000000000400002400a000000010040000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x404000800a00000804000000000000400002400a000000010040000000000 (by simp)
  refine peel_all [42, 52, 85, 87, 98, 101, 122, 174, 183, 205, 207, 219, 234, 242] 0x404000800a00000804000000000000400002400a000000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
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
    exact (j11.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000000000000000000000000000000028000000000000000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4040000000000000000000000000000000028000000000000000000000000 (by simp)
  refine peel_all [99, 101, 234, 242] 0x4040000000000000000000000000000000028000000000000000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
