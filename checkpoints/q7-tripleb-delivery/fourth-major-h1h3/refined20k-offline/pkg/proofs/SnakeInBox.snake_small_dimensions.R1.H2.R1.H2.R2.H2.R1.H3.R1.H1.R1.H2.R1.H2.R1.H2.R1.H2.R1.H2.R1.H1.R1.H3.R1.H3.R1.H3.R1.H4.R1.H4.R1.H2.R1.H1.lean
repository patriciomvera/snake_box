import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x152874)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1be17c2781f) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d234464889)) (.fork (leaf 0xf61d439833) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1d21a433865) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235462855)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bf)) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22844c889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ea1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c632c61883)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4e891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15222414809)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x185703604)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619431823) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a23346284d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4b88f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x101153) (leaf 0x72064)) (.fork (leaf 0x1622bc56891) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1bc33827) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da394628a5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e821) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e2bc4780f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x154878)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xe619c32863) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x107145) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45689d)) (.fork (leaf 0xf21a432829) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1942a835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1942682d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f891) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x15e2444788b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xea1541a815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x18c7112ae)) (leaf 0x1722dc54839)) (.fork (leaf 0xe61ac31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de344678cb)) (.fork (leaf 0xf21d439865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c457891) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1422744a88d) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437851) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16228448889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x153876)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1021842e851) (leaf 0xba15426845))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61dc39853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21a433829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d2394718a5)) (.fork (leaf 0x13e2744d88b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d432835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1aa334628c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844f899) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda1341680d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x188f0a2ac)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1c61ac33863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a3144684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12581a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf61ac2582b) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc33827) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43a859) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x16629c51883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a224447889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x109159) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15587a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd619431843) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13e2644b893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e61ec39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac3182b) (leaf 0x11b806))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18624c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x4f01e)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1762744d81b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca35462845)) (.fork (leaf 0xe21bc3584f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x15e27c4788b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b7)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1b432825) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ce394718c3)) (.fork (leaf 0x1422644a889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21b435865) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x14620c11803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21a433865) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a232462889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12e25449883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2e45b8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 89, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17a6ed2a4)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1021842f851) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x16a2644a893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc31853) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d21e434867) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2544681d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a855)) (.fork (leaf 0x104a07) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f478881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17e2f45d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e639c718c3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1622b45288d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1da1b435865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1d239454869)) (.fork (leaf 0x1c22844f89d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1568fc)) (leaf 0x1722dc5a899)) (.fork (leaf 0xd619c31843) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61ac3182b) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4b81f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x7506a)) (.fork (leaf 0x1622bc56831) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xde19c23827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea39462865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfe1bc3584f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c629451883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722d459835) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xce19431823) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a23346584d)) (.fork (leaf 0x1e61ec39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1d21a432849) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1ce1a433827) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b62744d88b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0x12789e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x1da1b42682d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844e899) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4888f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc598a3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2b3)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd219422825) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21d439835) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1962ac45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ba2844e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e234466891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622bc4782f) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436851) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a22c448889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc598a7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17def42a6)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b63346588b)) (.fork (leaf 0xee1cc31853) (leaf 0x123896))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21c434865) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ba2744681d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ea3544a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023c460881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17e2ec5989b)) (.fork (leaf 0xee1bc34867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394718c5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762d459893) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1578fe)) (leaf 0x1822e45b899)) (.fork (leaf 0xe619c31823) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xea15429845) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c457891) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c234467851)) (.fork (leaf 0x1021e42c839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2c45788f) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121812))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16224446889) (leaf 0x130830))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x184f022aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae2644b893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3346584d)) (.fork (leaf 0xe618c29833) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3184b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1be3646b897)) (.fork (leaf 0x13224444809) (leaf 0x12b826))) (.fork (.fork (leaf 0xe615429813) (leaf 0x5b036)) (.fork (leaf 0x1622bc568a9) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ce19c31827) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ae324638c3)) (.fork (leaf 0xfe1bc35867) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63746d89b)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2bb)) (leaf 0x1722d454839)) (.fork (leaf 0x1ca19422825) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce39471863)) (.fork (leaf 0x1b22644a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19631461883)) (.fork (leaf 0xe21b43582d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12222408809)) (.fork (leaf 0x1822c456891) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba3646a855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439853) (leaf 0x122894))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13625c49883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b837) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1528f4)) (leaf 0x16e2cc53897)) (.fork (leaf 0x10aa13) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d21c434867) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2744a88d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3646a895)) (.fork (leaf 0x102a03) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f47c881)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x63e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e639471863)) (.fork (leaf 0x1b22e44c889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da2b45588d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1ac3282d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1d239464869)) (.fork (leaf 0x1822844f89d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x19222424809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(finish h)⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15687c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac33863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3446684d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61ac3184b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c63897)) (.fork (leaf 0x15226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x108153) (leaf 0x73066)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da39462865)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c66851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc35867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14e29451883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6589b)) (.fork (leaf 0x12223c46889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1548f8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xce19431843) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61cc31853) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d21e434865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x85)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea39471865)) (.fork (leaf 0x1762744d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ca334648c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4888f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18ff1862e)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1c61cc35863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x202384688a1)) (.fork (leaf 0x1422644b889) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xf21d439855) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023045f8bd)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17a2844e895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2023f4768bd)) (.fork (leaf 0x1de2c45788f) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0x1021c436869) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a228448889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1538f6)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x1021842c851) (leaf 0xda19426845))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x123816))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe21a432829) (leaf 0x11a804))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3783f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023e460881)) (.fork (leaf 0x1de2fc5782f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1622b44682d) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c22844f899) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15787e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xe619c31843) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12589a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0x12c828))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc54831) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1422744d895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c234467891)) (.fork (leaf 0x1021e434859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14224446889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2e45a895) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xd619431823) (leaf 0x20238440861))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16e2644b893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3346584d)) (.fork (leaf 0x1e61ec39833) (leaf 0x124818))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x18628c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5602c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ce1dc33863) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x19e324638c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844e891) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba36c6589b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762dc59833) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b9)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1d432845) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ce394718a3)) (.fork (leaf 0x1722644a889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762b45582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x18e31461883)) (.fork (leaf 0xe21b43584d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a472869)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x18620c21803)) (.fork (leaf 0x1622b454831) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1422744681d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1de2bc558a7) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625449883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17aeee2a4)) (leaf 0x16e2cc4b837)) (.fork (leaf 0x1021842e859) (leaf 0x20230440841))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1d21a433849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b23544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023f470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2744d893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45282d) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e2d459893) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1887092ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xd619c31823) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17e2ec5789f)) (.fork (leaf 0xd618c2582b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4781f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215429845) (leaf 0x79072)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4768e9)) (.fork (leaf 0x15629c51883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xea1941a825)) (.fork (leaf 0x16a2cc52835) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x181efc2a8)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe61ac32863) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da334658c5)) (.fork (leaf 0xf61cc29833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d21a432829) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x87)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ca354668c5)) (.fork (leaf 0xe21bc35867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2b5)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22644b889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de33c658c7)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023045e8a1)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12620c09803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1422744a81d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c45782f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d232463889)) (.fork (leaf 0x1021c434851) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722dc59897) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e6f52a6)) (leaf 0x16e29c4b837)) (.fork (leaf 0xd619c32863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744c895) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1b633c658c3)) (.fork (leaf 0x1e61dc39863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1822f45a89d)) (.fork (leaf 0xf21a432849) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x20220438861) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xde1a433827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da39471865)) (.fork (leaf 0x1762744d893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b45288d) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ca31461845)) (.fork (leaf 0xfa1b43284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f891) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3344684d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c457831) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2744d81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e234467891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1de2fc588af) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ae33c63847)) (.fork (leaf 0x108a0f) (leaf 0x121892))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a224446889) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ea2e45a835) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1857032aa)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619431843) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16e27c4c897) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19a32c4684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3182b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1b235c63897)) (.fork (leaf 0x15224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x6a054)) (.fork (leaf 0x1822c4578ad) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xee1bc33847) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3b472865)) (.fork (leaf 0x17627c4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1cc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ce324638c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x1e62dc59893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2bd)) (leaf 0x1f22e45a899)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722844c889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32835) (leaf 0x12681c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0x11e80c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14227c4e899) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1c23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c456891) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd219c32829) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1de39c71867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b235462895)) (.fork (leaf 0x1f61ec3986b) (leaf 0x129822))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b234464889)) (.fork (leaf 0xf61d439853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625c49883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e9a1b1c40f09610d4e19a8331038d0c8619c8320833326940cc89aa86a32e745a48812869f0544235434d964e2c2a1a5c71503910d26389878e868f23ac4d24343935a31c44d54341961a2e9a197ca45148e0722196c96112b60742195cb45174d0ca6211855f0a450c9e5098a1b17650c962b18b5517390c8e4da89b903a10c8619b81c6863f025c128431d8e26291c377431b8f3231543c9431188462e8c20b843317422ce418843198202040c0e7431598021fca188c8d5154629aa187cb9d04b62fac12b430d883a290c5d0430b8e221c4c5ce855f17450bf61ce839b038d0bde1bf8385039d0bce81990428497092c74f42f184963a72177c24b1d350bb61258e9885d7092c74b421f843e36da174c21f1b690b9e10f8db285cb087c6d842e3843e36ba111c2231b510b861118da685bf088c6d242db8446368a167c2231b4108a61148d8a859708a46c442c98452361a162c2291b090b0e1148d828583002c6bd42bf84d2349215ec2691a450ace1348d20856309a468f42a98216340a126c24d19e50a8e1268cf0849f093c672426d849e338a116ccd504da08b4663429584da330a145c30b11b22e82144c9e718ee27aa143ca05143227aa142cba3168a23b45484283968a2c22139ca1913c909c6331887284d70784306860084bb03dc5cc424b9d26000474a4249810601e2014c35700520d7a118ccfb19fa023e30b808f173d08a66bf81e51b01088e6ce8d9f02a71c6438d8b9d02a62e8a110cd8d17ca363a10fcdab03da36b2073cd6b1ad22f7c69f40dd9aa603746aa400b801635946a98d55021e002c12082691aca039c68a8d251a6e002c134810b1aca039c6b38d4b1a9a34fc6998d2304e2344a087cd2917ba34aa073cd551aa6342c5ea8d0c801709cc07382691a4e090468c825d1a12093467c810f0442088c1148231043e002c820903f1911002e0058c96843f087c6524231849232ba114c2311979088e1148ccc8443088466e410f849633aa073c2690482042c126824f1a7634f46948d2b1a4a345468b8d0b1a1a34146798ce501ce08b41118cc5198e330465a810f1965039e66a8ccf19a2039c135427384d209040858d4f1aa234fc1378d371a4a345c138cd0319f62f3c67e426f9a7e34a45ec8d2a84db09b465881db196509b61118cb484d71aa45cc42699a3607ac68e424182160974683410b84d209ac120822d0446335c66c8cd1198a331c6608cb5021632ca135c24f19cd09a61268cf484bb0974127824b19d109761268cf6849f337c0018ce0849b33b40f08cee849708841208cda844308a41108cca845308c41148cba846309241188cac84930924125903f207a321a125c00b1929092610f8ca2848308841168cc8844308a41108cb8845308c41148caa846308c4120903d20763212120c00b192508c610f8ca0845b08841118cb6844308a41108ca8845308a4116903b2072320a116c00b192108a610f8c9e844708846538223045240dc81a8c7e8453002c6464223843e326a110c221044640e481b8c808447002c6474221993a087e5ca8c9880172e446454009801230b4005421d801230ac005421b801230a400542198012309c00541ff8012306c00540078012301c0054005800a2f0c00341ed800a2f0400341eb800a2efc0034003800a2ef4003400180022eec00141e580022ee400141e180022edc00141db80022ed400141d1972e2e4c5d741cf972a2e445d641c997262e5c5d541c797222e545d441c596fa002a0e1cb75001506fe519800a837b28bc00541af9456002a0d2c903000d068e47f8006833f23ec003419b91ee001a0ccc8f5000d065e4798006832723c400341919182000a0c7c8bb0005062645b800a830722cc005417f8e5a001a0b9c729000d05be391800682cf1c8400341658e3e001a0b1c643000d0586320800682bf18ec003415d8c6e001a0adc635000d0566319800682af17fc00141558bfa000a0a3c5f5000d050e2f98006827b17bc00341378bd2001a092c5e7000d048e2f280068243178c003411f8b6a000a08ec5b30005046e2d88002821f16ac001410b8b52000a084c0070b4e0012082c0070b4a001207fc0070b46001207cc0070b420012078c0070b3e0012077c0070b3a0012075c0030b36000206bc0030b32000206ac0030b2e0002069c0030b2a0002068c0030b260002067c0030b220002066c56b0011032e27b80088193102c00440c5865e0012055c32d000902a61958004814f0ca400240a5864e0012051c325000902861918004813f0c84002409d863e001204dc31d0009024e179800080ff0bc4000407d85de000203bc2ed000101d6174800080e7059c002407182ca0012037c163000901b60b0800480d7057c002406982ba0012033c15b000901960ac800480c7055c002406182aa001202fc12500010176091800080b7048400040598156001202bc0a9000901560538004809b0294002404b81460012024c09f0009010e04e80048067026c002402f80ea0002016c06d000100ae03480048053018c002402780c20012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2e7212cc259173912d625a8ba48b7329b45d045b794e22e822dacb0d174d16ce5888ba6801300245bf45b196122e9a2d7ca67174116b65898ba68b572c3c5d345a996162e9a07ac0f5173103ce0798b988a4b14945d345a78d6e2e622d2c1e10c01168e35d8b988b231ac45cc458d8d722e62164c6b317310ace35a8b98849f00242c640b5859202d46b980e71ad235ac6ba86c71aaa35646a1824f1a521964695410f9a52199469540b58b220acc6aa8d53021e0acc6a98591016a093c6a28d2d056214cc11882a304da159c14a8cbf178e3302087cd3f1a86043c12740b59a5202d469545a183de167e16982a088b33d1422c8f468b3b21a462e886c8b3727ec32b8288867b0cf419f81c68b33279463a89ea8b2f37b43d28dee8b2b106c0e345678ace334a159c2b31ab90ede1db90068b270edc80245918566357a118c23119fd14ce2998d0e8b1f00fc0158358894b098c13081cf060612941af43879e060e1c782458b9c7a20a471f45899e8a26ec7a34585812e28745cc45839402117c4f3890d039116061ab80a306b115fe3d981e703a215e600281ce8ae739e44558e768adf392c7268e3d1c7e38c46018e288adb3c0c4b18f048ad7204c5ce4569914e219a271c66310cd12ae56f84e317450fe61af8bc506b50b06270826e857b0fe414442a9829e228c5ce426f8966304c255426997420c1c2a88440848326dc4d98bb284532e743158350841f084410781c6844718ac35842218e2e1e3a10fc13b08e9042e1ef89bb173d03765d084170982110206dc1db0b6d002e1108569043e088c1268d9b04520af4154800b021609041348d7b1ad235f4694826f01b634ac6b5866b19f9036e6818d1701ba34ac6948d6b1ad2342c68680db0d3e2e6206ecd251a26348c69c8d4b01ba3582154c2a91a660b040738d46857b0b0407382bd1a96358c0058d7c8ad305f46e242219bb2375c2b482211b9115a61268d9705c20ba4165c17d1b85093616585690566358c12682bd1a9915a66bc82b31aba354c6aa8d771ad62f846b442b3849a35246a3826f049f08b4697424d845a0aa469a422d856615a42b5824d049e159c116456b846234022b4c5331a21159e66785e119a1001e74280071d0d158675f80051d81156676689131d9d13ee7ba8a1f1ee513567eb84d51fb10ede1db900309e240021dbcba1076e400c27d9000876f0edc5d3454ba046087481242bfa056002481642bd855234e415f853304823452154c2bd0a9608c4154454b8a66344a0becdb91b7605f45d245499d6223bc759454584c608e42a0c08b13f62e7a29cc251173914de0e4890f13c914ce68580991a1914c66b48d6b0dbe1b640e845299dfa3c3c7888f031e0a3bdc60b8eee8a4f07440f581ce8a43106417f844a8a3b25944b581d08907054c04c880f04a105967dd84831f79051e3c98165028e0742288c1e9176105963c781650f25141e1cc838f039d141645787110f1d13f65ce81490901096e12d8b9c89f7150427cc4f1174113de2948ba689eb2e6433188a70d6113ce0bc84cb036513c65928545174d13be5cc86b502b213b636081d0894b097c1308265039e0e2c2528bb089d707c40f981c689bb0d7c0148ba108921104055806d039d027604e81ce859b2ec4166825f04ad135e47689ae899f2e942658175095913365e8823a898b0984099823c89770c640e7803d01b112e62a582650471129e0a78250894b12ec1c6835e88ff07cc03c447d9742130c20c8440837b11f423f81ce831306f40c481c3176502e605b80b9038d127e218842f038d12665cf899318d626520accb990d6a0564358449785ee0d6224ac2a1180a21ca249c98f173d12365348ba0834b26bc0d289a48903098412c447b84a2095c032847984c6073a23bcfbb154e3ef223ac237179a08ea238cba509663054256430d861a12b2237c66713c90fa644183e888d315f432b88830e6622ac43544659216072222fc90b13cd115e4418456876f400480183b716522e7a22cc9cb138a074222bc7330c96229c435444f8aa20f32226cdf31c1110f671e82671c7d10ee61b86ba81f703ec5cc44398e6621c221bcba50846137c20a43438c4e0d0a21acba50846138420a4433935e310c4d643ef94020fba210ca9518de2a6220fc6f70ddd10562558ba488273fac10c8fec834b05740d2440d91d62a42205c90913d903f607e8b98881328741a140f797322f4c07b4099813218b45cc44079e3e3cc20ffcf7f03fe3e021f3d00d07cd101660c852a880720745ce4401882e14921fec65710d90fbe32b890913d10fa62be864b0e660daa10dc21b202d0f9e10d901487b72a8454f8bb287af2a5c5d143c78d6e30d435c43b3968a0eca1d3c3a717390f0e323860087831f2c37743a596a20e921dfc65713d50eee7dd84811f790ede800855320050ed64ab8c3912a90ece47689a48437404410d901287631c5c54843a387462e621beca0112120df21d0cb990bbe0e821d5c7e30fc207221d4c32f16110e9e5a383a58e2e204a1d1c6b1188a1aca1d0cb99114e192c358439f8fbe1f740e4438992120db21bec64d144227a21bbc78f18b21e421bac16103a10dce59e8b4317650dc6473894c86df2e9c0fa836e834b06940e8436f8a7e14aa1b6ca1913dd0dae453886a86cf1f645d34099813218bc5ce43658a4e)) (q (ReplayFast.packedGroup 6 0x187c35f86bc8b7f16fc06d46d585720a9443646d38e7e1cf40e446d18e8212b2367c175038d16e65d08bb307b62b1c2dc46cd918e236c2f446cb913a22b41ed46c982b20acc0a186ac884310845d146c585a20a820cbc94d12a2065c0a346c38e721cdc0e446bb915602642c846b9825a05360a685c48d6f04b40b585c48d6b0d64605835c883f1cdc20f46b3947228ec0e446b18c3e20942018c570bd91a8651c86a089e313c429e85aa8d5f071c27581268d5b2a8c55281d08d571074207842317421aa659185a88d4f22ac168886c83af075c01f80fa8d4b150c351c4f10b511a8646685f48d3f12b45f884b48b2b10642ca469d85f6172234ccba70a86080c27b4695973e150c04283cc8d23083410581c68d1b00e42a946898372074c0eb81ce8aa70c1c268835689e313c42a98ba08d0b00fc0eb81b48d070ad409681b0861b28dc18684c1174119ee01b81870b8119e632d85a48cef28fc52081c88ceb27f41fa8b9e8ce71ccc43d886e8ce31cfc33488668cdf130419984b08c033c9c79d45fd9e4e3cda2fdcf071e3117e676f8ef28ab33b7c77c42eb85d615622bfce431cad15ce7218e5c8acf0d4c71645619c2e38b22a5ce171c650b8e1718e0882fb05f46f245499b9a379229ac17d1bbd0b6e6e68dde8547001c2b98f08800f001c2b08ef4800f14d415182db000e3aa229ac5491dc10a8e29a82a30bfa39ba29ac5330bf63962299c5270bf23912293c3530ace38ba1a9c3530a9638621a9c2e30a66382a166cbfb0a762e7429a82cc85c70b3c1718df4859f05f41678de08493078400982fd049105f6161817d1b9d00c6007800d03b6014c1a9803089ab0e644b48973071e149a214c7ab03be15fa209c73f114e197c43343c18e7a28ec0f287130df20f021e1c60903c21f4c31383c2845b08b4300426d845a356413684d51ae10b0e11682c30852356a1dbc413076d13ee27d83b68cdb3ee47e4466b9f6e3f22332cfb91f8d19267db8fc68c8f3e547d346459f2a3e92321cf6305dd19067a18f548c7f3d047aa463d9e863d4a31dcf411ea518e678f8f328c6f3bfc78946359e023c4a319cf011e2918c61738eea8497398c125462f9cca092a316ce3b1c9d186e71c8e4e8c2f38ec728460f9c22388a005c00b1c01181e0058dfe8c033564161422d8c0208b469846019a5a351215fd01b057d0ba680c82be85c3406c80f42cba032407a05ac0b51bd10a5605a8de6801702d40058dea849b0a546e840b58c020b2c17482e1016a09346cc4601852a37522ffc2951ba50afe80e82be8437403c10d43b79ffa0eda2c9cff90b25104e7ea841289f73f4c20942f19f9e0bc2177cf7105dd0bb67b782ec83ff3db40ff84fb1ef107fe0ff8f848ae73bc42b0c5491db90b9e75782e685cb3ab417242df9d560b7a2accea705b5152600385590ac23a942a48eb48ac3158476145598ab23b42125ce7504950b1673982c4856339c415842eb9cda0a8a003c5fd05d6001c73585731cf5001e0038e888bfb39542fdce410bf338ac2b3ce150a97381c299cdf105c73774167c17d1b950b0e6b7826c82fb13540be82e3059e36446b682c282fb05f46de44d59aae10a66968d408463330411842f3997e08c215fc2f3057e152c81442bf857e40c2179c2f30852152c8134429857e40ba209c4131fd213547ef441388263fca178c2f11fce13547ee42f188263fc2177c2ef09f63df2177c1ff1f110bb617684fb1ef50bb60ff8f8685cf0b9c17685491d790bb62b08eca85cf156476c42e585ca0b9c2a48eba85cf158476442e58ab23b5a16fc2df05ca152475c42e58ac23b1a16fc5591da90b6e16d82df0a923ada16fc5611d890b6e2ac8ed28497092c16d85731d050b6e0038e90858b0bc416285731d010b160038e8e85630bbc15885731cfd0ac60038e8c85470bb415185731cf90a8e0038e8a852b0a5417380b51b2a0b7a14ac17d1b8109b613682e505b60b146c9426d82fa36fa118c2b10a6608c4151826d052a159a20ec4291746107451e8ba08bef3f842558fe285eb3da47b382f51ece0fd47b442f593fa2e7a04ec00106be00a404e82f48ac7157c2b184d7174511ee23d8b9c88ff078404b847e824f07940c0814b024d17d6000890f11d2230a03cc1e1010201e2271c8a709c513360f080af012e01e2240c26102661334262441f83ca107a233c1e108fd118e5ce814509010d3e5a28ba316922d2c1a78b9c84a32e74231846704a10cee19d82728be72e9c5918a3f16150c760f2831c86530ca45d3426f84de2e92135c6670f9a09aa07dc1b317c606d207bc0f701f502b60f580ac8a5714ac5d345238a462e9a296c52d174d11ae2358ba28be3206c5ce45ef902e2e722f6c819173917ae40a8b9c879b0f345cf45e98002230a10cc21915e5179e5358ba08bcb2a4c5d145e395362e8a2e8ca951745173e00289048b972a445d1458795322e8a10ec21d0b0d172600082f48b8f264c5cf444188822e822e2c1e5024d0f2e1e58b9e879f0f3c5cf43d187a22e7a1eac3d5173d0f4e1e98b9e8b87078403c45c183b600c2224c449174110fe21f8ba0888b11145d0444388862e82223c447174111b62368ba288e711cc5d1416983da05a2259c4b3174912b62568ba4896312c45d244af895e2e922ddc1e50ddd095612a8b9c84af095c5ce425384a6) (q (ReplayFast.packedGroup 6 0xaa45d148478cd2199c0e442a983ca17144018153108e0aa45ce81c90c5215aa429c099134905360c0814c908b19a4422485194322692427c90f11ce17a2426cb010b3920ae0ba84cb0602073c415859c9097243c321484581a6033c4224849914a15aa423c2a90ce116de2db8ba08ba32e8c2f18c550ba1016e02d8b9f0b35125e26584968d6b1ddc00181ce894b1ad401e84a4908b21ec36188688b6f179c62785b690871f645a38b14892f01040d843b98666125a02fc1310469016e32b805f0942132c1dc857d0a06145428d81e500b620fc3f1853289bb2e8418384dc908323ac2f4405b9106016a41fc273143220f6488853680bf132c28a805f1226195c139483b973a09645e98254907304b441bc2b5046920b632b8a0113cd016e09682b90b8a016c11a44d787e61bba0a7c3f31039017e0ba84b080b7017c02d8027036e018c0a7444395ba0a121b5ca1909ad0d46399836a829f016c0e780a5018a110c02d815316461f3c4168b15146e2e8c154814f06a22e7431486710ced0ee61dc84ca9067198c5cc43b9877228041c4482d96922d14416482f946e2d1458a482b857220aa339c8a30ce520b65d18803173920ae0968026877315f428185150a16146c1dc865706750ef643d888103650ee61dc83bd06be00a405481cf1053195c41487cf0fb22e740958261028208ec2e2874110120ae4435482982ea04a42e280650b3a21f4445823a904f197437c4821974e1cec2d541e7968e16c20efcded1bde077c0f381ce89db1afc276481d860e13041ab481b836201a40d9481997320acc61f858c902f242450089e8902b08d4035823890270c041af48118bbe0aca407c8a70dcd10065d3853d080120365d084c104d10ea65d38b4707511a665d3880d08621a6424f480d974e150c295852d04020bf234cc2fd0d31202645588a304b10d561aa8c1306b9191e2a183cc8c87288433189e486d7198c1b545ff83da0742299c6570b390bce325887085970bcc16542f585ea190a0ffc2f503fd04ee09d85fe85d71ca417542df8e520b7a118c13b046214cc72e42e58e520b92318c7290c610a5609d8294849b04ec126417d846204ec0be40b5827602d2003c13b0e5208c40034567827608c42b34527827608c429342a3846204ec39482a31e3114d6118813b0a690b8e09d823105c50b3e09d8231059d0b0e09d82310585039e09d823101cd0d4e09d823106a638ca307c00b0c1d13ee17984fa876f0bcc1db42f185e60bc22fbc5f70c8d19162fb864485db0bd417642ef85ea3d9417748078bee3e42402c5f71f25193e32786530391200e0a785c4804f06c401381b68ffb2e8c0a882588ff305e45d247f1831606340e347ef89622fcc25a47ed887a392a277cb9901f2174c277476f93f61dba3f5c5df15ba25323f2ce3d04fe38fa3e0cb9f011a15441e547bf974e1f645a485b08f7b2e745a387170be11eee6b586c71ad11ee67e18fc508ee3eac7d747b7899605e43d6c4ad184212ba3d2c38107062ec21e4ca1913e10a2e14583c9011e124a3d1cba5099605c4258479f810e098c11e426d8aa209b23cec21b0b260f9c3cc45eb8bd6317c2b54607954e12245d1400b8276181c0058ddb03b1002e14a800a8bef2e947c5841d1f1904ee6c6813b1b1d0bce2fb8ba484630bcc02282308f33408415f47978cba18942d2478b82f21dfe26f84b68efb165c6e4477b806a130c09c81b08eef2b1456181d08337066c2c346618cba19840e4471d8e3a2e723bac0530ee9064e0cf8193135d1dd601a85c08ee719d44f647718b4e048c2c8476f8c2a124a3b6cb9903a21754277461f97321afc30f85a68ed723b454e4317862e17221fac3f514222e7a3b4c0390b811d8606283e5039d1d7e5cc862b0745066e0cd85ca8ebb2e940bc875b898612b23acc071039d1d5e3ce81d082bb269439289af02ba07423a4c62b134909b60468748845b38f44188e3e81cf08b4073826c8eab3b8c77b47539f762b147de41d99bda07646f747519f3a3eba092c2210e2e04923a7cded0f6637ba3a6ce131c3505ce5ce870b0f2e05cc201474b973a1c2c2f881730f2d1d2609c823482c738f441a8e3e82bf058c0af85c6840f04e422341678bda059c2b54205840a081c0e3474783f207ec0e3474592a231b44a947439bda1eac6f7473b968a15945d14731935e05744d24229969218ac11481670bd9049609287968e5f177c5cc46e9973a208c374472d8b760722395cf3d1e9d01ee03d85c28e533a841848ea28e4f137c25a472591c226bc0d189568e470cb40e888e112ad1c867d082e99f663f0a085c10b039d0b2e27d82f10436164c16583e705d11c7e41281d08d3f386c71843758d3e2e920cccb990c5626ac0cc83750b4d1c7641286230bd91c6e5cc8a25173218ac2ef85908e3318242d2417f973a1c2c41185f082df05fc0b785f08e0f2e940bc8705974a130c238470397321afc31085a68dfb2e9c0fe86fb8a86149237cc6270b491bde5ce87170c562d442b5455591061b9227cc55509f11ac63588b9c8deb12ac257430985160c245cf46f3895613a44a646f1919e17d2377c4cb00820d5a376c25517d2095a375c1c90da6036a374c70f0be11b9e43d86e58e6621ca371c4ab095d1a8e29e86a28dc312ac26f894c8dbb1d040bc88668db7219c62d886c8daf) (ReplayFast.packedGroup 6 0xac639482b085d71ca417542c58e520b12317c7290c5d092e394824a800f1ca400342a38e520a8a4b0cba10aa204e421f8c1d0881257e2608ba492bb0fcc5cf44b78b2a130425b41979442065a4adc73d09c525665d28423096125565d2840f1293130c2584947854a1b121a6c34d174d24fe09c82a50e8e021411a474d8c9621f4439456f9c9615bc2c5874c927b154411a493b89f22c8c11a41918322181c0e7441d883a2e922dfc5d90b7d0c96192855f0bc91d2e5d284cb02f212b20b9cb9d02e6310c3a548b9922222e249ccf0312e63c1249bc43d1c8d24d65d284cb0da11ad630386b48e371c6c4578b988a7714ec10e4933922217744a649319746172c63c85e4925f27dc48489ee8ce71f0c339492d8bae25cc4a7492b964220ba393cba50e4e2fbc21b411f823e1f84423492987362e7c50c89fb077d1e4e2eb87a10f25249e33a89f70ddd249606880cf0cd220fa490c00503a1247e3e7880e8d6b064435a4919810e036248bcb9d05a6095c0328538811f08ec11b82b9011e1a4a036c06d0891241e3138590920b0eac41749038fb223ea238cba5099605e42384899812a2262205ca1908150996132825f176124065ce8261029220ea45ac09911691f463e887d303911ca673482b91ccd02d639480b50ca6378a05ac0b51bf5194e6f68def17ee376a2dfc6530b7d16be2d78c790919200e27c8b2107a1109e0f88427100523fe04682b5046a23f65fc823291f7228c3a088668df72e9c17e86fa8e4f108c39346f182f61bc232fc58f0491196e32d865f039123e60e78473011602b60258057006602b247bcdc90a9237dc6fc81d91bb60b6a478c5df11e11b160f786c491eb192c43948f3811a08d2478c8af04411d7e5cc8a250ebd23be50e89e491bf2e7c1e98bd107a918b62a7821c8c2f18b430b8e3d1c7e38d47148c031c4d201615386cb83fa0a82087cb991aa6043c0734645828604dc2c645f797321b2c3644495892a21a2177c2ef0bed0b7e177864485630ac416f4295852a37ea394c0b51bf917de40285f685cf20147d142e585ca1ca41738eec916f0b94774482185ca3b9a176cf6105d915965aa856517391ff607888b68f6f157c41042f3914e0bca3bacb49173a2d1439d87fc89df03c427746f181621dd235cc7b7174908a61148b9c8cf728e437846798f9a183433c416b82d61ae2337cba7164228dc58545ff8cde2e92215c3390cf509260068248862f10ac18b448592d2141c4b985fe82cb3eec7de816509090536213814c8fdf1fbc5d248dd8f9a186430286788a9304ec2a448db93f619344f548b38f8e22ca45ac8b5173917ae2f58b9c91b3054c38b825b05a62e7246bcb450b59234e59385aa91a32d242d54425884a109c0e348cf91461b4c43948c9974e127c29248c791da2e8a462c6571187228c3ec855491830c842e448bf898212b245ecf5f05d922ee2ef878e916f22dc5d044d389a6087245cc5dd032d22de35686ff0bcd22d6169830e91671834198454593f627aa2a0c0bb017a071a17ac2f50c89145e23b8ba2859f0b3c171844d03b2376a27fc51709fe15045f1812d051215145ce89fb173e0bf40ed8a1913ca243c5d2857d112e1674451868710ce0cc436947b98f7216245cf48b193f627aa019c033009208e2450c90f1222225a403cf4b03ff201c7ad81fe912b220c44a489f95763ef2086c10d0d8e2e62376c6ed1739015e02a80590471012e0258057047122660108019173a0b4c23d47578f421d5a44bc7d70faa07223dccf4507ca3d1a3cccd6b1ad204343dd8b988cdb2e847cb8f9d1f6a19b427d821b0f320f9c2c987b905e122564358c6510d10e5e78183971e090e4e78283931e0522467818c171e09150632b84ff0a2e28644f588910a2e13fc50c889513d6150411a8237054a0ae41318b9d0fae167244ac263009a2e7411a82a505722794487891103921f542ce48918a8208da446cba509962232447c86b10d222ac632825688cb2434232488d8e8212c2445ca210bbe2542443cb99144216420dcc1b9179206da2f7c867188e21ba2f6c5ed18a617ba442c7c70c521c62440c6510c121f1c19840a98152073a43fc235009a08ea43acb9d1c4e162c432ce311c8d1c8617888050e41218e7e182f086db09cc624836c88f327bc62489e488e7098423c446b88d6028423948618e1a2b743c88c5d0f290e961d28b9c866318a42d2431787360bec19883168e6b06340068339006e1cd242dc03706ad215e33188548adf39342b78e271c61215650e8598878f0f1c5cc484d944e166239ac1c7017217022dec5dd0e6a036e2de80da907b08b40b181d0890b12145d8482b855606ca414c83d13c91dbe1ad8c0906b1182e26083b8894b1304252458f815e02c40e345158b02163c0e744938cea27aa243c8051f41117e0ba8496823f117c4f3890d0755016e28c851b0a1614542be805b0a06047c32b81e50fc620fa154cc0907a1047e08f8ba10262047c5d080dd060e2e7c4fd82a8823f195c08f8493090e19d44fd83d5173e20a44158883109a2c52249c65705122c845cf86570cea0f54414882b11061672243c65705110aa632b82888323121c5538ba2823f04b45838aff15f207941548ba10cae03741848307173e1dbc4fd828b13ce124c11a81910c160ae40e4811f10d10aa60ba8a3f146e)))) (q (q (ReplayFast.packedGroup 6 0x1ff607f87fc90eb25ac5d14207840e2e8220fc7d514761c5420f4177926e21d2039c05900e500c60bb80308e433cf439049f793ee0f22536cb9d0fae18a445183a494d702042664849973a18ac424470997462a94384896a94d33d3c79a8f3c94cf071c189c3130b9111fe042847e93fb2e8c4b585e316a6120a4a3c16d128d123e248848f039d0f6e444887907b51f1e17a8f4f0f8d17ae5ce8b51114617aa3ffc8a30f8621ca024c539009209622e7cb4d13f90fd63ff85ce86b70fd41ad4a559c8e15ca49bca55126d0e2e1c5847292573cd479c45cf86461ab42e781d089df0eac49542b1973203e4277423184620ac2532c53d05fa14b230fc6ad0bc5169e5cc862b17462d4430f85a70ee21ab44b585e30e1e23942764a638902150c47c42cb9f522e8c5d08f9708ee0b2a530c44d0a95297e50c893291ab189c1e345cf91ca23542e74a5b973a2d4431588af0bd71c5c2f548f791ee1a4a4eecf0d13b9296632588a5147929562bf8e4694a70cb44454a519ad604446b44031817a00c2527c2d7054114ee6b481130a7515fe2c58e2885d715fc1754a4d80720d6a4b4c2e71f6507ae4b4838f05d607ac2bfca150afd28ce05581ce931334fc6e48a33089a00144c449399e063c1449c87fe9033175440c4a4b90ea10f472342358a36140c11a4035806a071a4e0c0411381290e72f82c483233eec0c88fbc947b1f0c43e886c8d77240435d402b805602a251acdf70d2520f63a7883c946734fc6e4844d059e1d0c2984a3186fe204a517c4291bdd28b626889d894573c2c4ee482b808220aa514c9f7108e0a221c5c38b04c9288e1008203038d094e5fc8252943f08dc5f18238942f113470e46ed81321bb250ac44d0ac1284643a8e47089a1f940ef4a0f8ac2267a506cf0b13ba3ca2505c6ad07ad28262d18a07800a20f20f5cded1bde077c0f589ce90eb387443a479d890e3fdc3ce4a05807206c24e3c2b11c3a396c43ace2710ea38c44e349ff9cb60ac23e3c8bd0c92121c3cecfb31f860bc43ce453b822a2ec21aec2b70a750ba61af8bc906b90b2e324848705d20b2a3bbcfbb0eee3ef2215c051016210aa1fdc2bb07f614ea2d0c0b3054e168233cc1c90c4e19e2151c2a3174117ee2fc85fa8f8b1f143e381c893fb22a400449f9812a073a222c445174127ce4718969129d27c64c0896493c72cfc5d946119bb618424efca2113d9184629a89de89330c8c308849893c3080434b49df889a1df41674861945200220a0c0f90ed904a60a081288f571eac43049cf8f561ecc0e849b5825a109a2d1ce3d04f638fa277c4ed09de174c62085a28d2f04b42e244218e1e108213fc27f139e1a5a400cab303a11ffe4b481d08b9728644f6459390021ffc2e543e78b260f9a4d6c9fb0c9a28744f648db943a236a4c8c2b9054a21a24c4c9ad13210b3e4d68989059d19b64da866c859726d416545fb9e2e17ea118c989135a08c231ccf170c71101e78b840682fb26240be4567931226b42b34527931226b42934535931214d2171c989135a0b8a073c98901cd11364d6844c86a726b44c483528c1f26b4307400b935a002c7088e24843726d410d43e7936a0f9a4eecf171e35276e4d68e0e8d2726b470645cd9e2e3c720eac2af03aa06da1fac5cd07ea0d7a2e6ca0d0b9a1a4a4ecc1390a7e112a21dc43b0b4d275e2ed894c933323b42f1452d974e14b45fe852487eb0fd44cc49d597461c34552896a93a707dc104859c93a300e41ab471f90461c7a018c0390061273e1fa8356825f04bc2e242a3827214fc2204007935a3c5c4c480070bf62244151479d936a0edc3ce49cd887a389a0dcc13303722726037823a8eef06440f587768d772e740a48b9d04c213f435d8254938f39247098560927724ec4e1cb21011a2e7a2b9c5730561270626881b0927b04c449e49bf973228844084073818a01cc0e749bd8c4a26820cbc159032d04a609485c49377234c5d349b9827224f2448c8911ddd26d64da8ba320122d4c80549b5a012159480549b38da6229c43946a38a7a2e9c27c86a318fa16aa13fc69718621a6a13dc27f04f6073a2e3cb9f13f6171a4d6ce0303ee38123f6cba509960dd23edcb9d1c5238d43f641f78fb607dc5ce49ab883a1b424d4c03f06b111162248be70889269e01f83850edd0ee601f83b88e433d3c39049a3890e3eca4d0c90f122207224c9c10501f21ab45598ba10982264a42dc3f310b503765d0830701b91b3e0bd86ce847b120411e499f8afe0baa305c1cf007a182a4cecba1060e14f42244999808a1a4a4cbc30706bd16f632a89110b7926562ca87f1095908f623981cf011608f24c9c53d060e105c22449919312077c3cc82ce931f384c21e8e1b10c926361698179055602cc2be82a0840f105c29f820692f7195c4bd45e98bd207224c5c47304b50b0e16189899a52196469549379c3a38c449b498790423bea200c53d082e10045fe852c8e4322f439042079742130c10349858cbe071a4c1c8a915b600224c0c7cb0f9a072213bc2f704ee1e924bfcba50afa25da161c2c301ce1eec6aa4707974a105c2be870692f7220c435497782f225be26584ae876b13541da496b87ae31c42c346f7973a22bc37b496590fa16724b1cf030a0e3c12394c2b11c8e396a242cf03090a3c12064c0c907a901561e6805507a9) (ReplayFast.packedGroup 6 0x287c28c8235007e0e3411a857d0fb200fc28d85030bba287c32b85190b362e7c02683010372073a1c6cb9d08e602942cd805885172c844fd828a84ef098413b42358f46132c3b7859b173d06762be865707421e8c26585dd00fa140c285851b0ae215dc61286cf02ea12a4250888d12062e7404b888f118200b450f838d0342067411a438d84ee1dbc2cd8b9e84ef098c13b838d072a073a460cb9d012e170c2cd8b9e911f04cc130823b0572223a1d0c57d1732249442583ab173228841d0862715790ee6265801900360ee2246c08d107212323d1c90910591bae15a88f28bbb15f453d448d867a12322e4c4e906661e8a048c741096101ee048807a80fb15f453d807c813b2c8c417407d8b362e7c17d859b0cae1464612807d11820a2203ec5030afa166c5cf8abf0116000428c851b184a172403e88df0cea2804265835700520274022865703721f8c3f083ab1342177437548df8cae0a222e4c6570a3230942e4891304e5230600b80150cea237c04f88c08373167415c888314c62aec0dc4abf8b3614642818abf05f62e7a55fc3cd0cea195c1444abd8da6138a55dc8fb17392ae6157823a956f13843d1472d8e261cb223ecba1027211f2556caad174d0aa65d2857d0e9501665cf82a9079d01365cf805905520132540ce1b0fb638dc2b7435397462b74540404d80b201341e74177858604ec6f18a351c3a0d4c0bb82308aff1f342d244bd897a12ba293c5270afd26c6512862113612ace30e85a48b87003417e80850b85079e5d387d903cd2ac65d38b450b611dee15a877a939b280432b840a8dfb2e9c2be86fc93930a244f7890f108d0e4609989c9037508c6161813b1bc628d416d844d0722384c2938231139a15ca3c5c4cb0f152abe3f885a0952f2c9c54b4aad8abe0d92550cba716422a824fbc90913ed2aae4538554906f04e441b4aa18cee16a2036c06d0881123e441848e833328740cc48f593f6195c1444861974e16a42d681f70ee91e6e203863a87f715c41fd427586fe0e1413a477194461bea309cb4d10c106663b881988b6f15f4435448d8de2071a1ffcba1091a2cb42db42798c261fca13ac27904e9093e2ae83ff049d1d5e3ab879a90932e7444b8848869b2e9c3e7834c91a72c9c29d408788e6021c0e742c98b1a312c16448d1910623d23e3cba70fb2234204dc0a701350c7e16c831e8c170984131860a8137026c2364641974e1f3c46945299dc614a477e89950c663cf42e686410f8d25560b889548b6f2e842db8aa1091922ce33388b2929305c44a44aa9934209ca13eca1d0cc6166213cc27d04f2073a54dcb9d05b22a6a0b5c20102d5227e7e582f08b73227c7dd40ad8c560c8c4728b511361021e04380ac891b2e842dc8acb174216e4599848c954f189c4d24aa3814a11ca4b7c17112dd2a6e5ce855f02a214e2432c87b130221a2263ce1b10ca27fa1fdc4c707f529364528222924315f4059818505ae201229dc5ab18fa16a2247c65710d10b1672382c484f720c4490827a822335ac6b481110f32123c29d43d78bc6315c1eb43bd83820ef2255c4ab17491ef678785cc8b4f169c5cc456d8ada3b6a1d3c2b5092d056e2b5815b0be105be5ce8ba3168e1c5c1d387bd024a056e0ad816e8f53058c282c7e5139d065e4518b990cc6177c28287a9032d0cd619a8a4c857f15bc15f874f14692a6629f81fd0a49281e5d283210e9510365d1873f0da60cbc206483d9c26389c5ce86930d3e20f215fce4b140e0afa120c3230f6209020cdc9130d7105be2c3819b02de0742397c72f110d293e26181390aa2112a15fce4b0ade1f94527421b84360afa54bc32f10852a5643e865714ed2a4e4fd86570b952a463d9879082ff2e7445187c302fd169e51285a68a5b3fdc296853f059514ee29d8d6a951f23b451287ea8aff15cc2bf8230951b177c0ac4a73914e1cf4369865b120d208e36784ac856303c415842ed9e960bb2122c0b314e5065e5cc88a71442065a11fc245047d1d1645b8efa8e473d34176470b841a13320bfcb9d0e16208c0bf432d865a1c8c2eb87448e5b1b4c39649b582ea26d24efc64d13bd2a2e492890484431b4c0e485dd11460882544c6690cce211c35988cd108126665d18b4513312a065d1871713b529f638a89a094f71f3c43e853294f31c342f24a778f86228c43841eb9db628ac4ee8f031e0a07ac2fc4a4f83be28d23d4cb99137a221a2a0c1fd054a1504527440397322e8c4ea8a1d10ea0ac438186ac82ff100c621817e8f4f1e9c3d48bb294eb308c29242f390fa0bca539c2ab02da293a538c0e705b529be31086bc94973c3c4ca4a119e6a17f241eca4b1422391c22680051079278623089e08473150c046823894cb1f0c3a64a2f9732177c457875e87170f041c549db97462d4447689308723384c70d854b14950e2e350884683c737b40f18dee84ef09941c8838a84eb09dc13a87a4939f28bc6f646b59f761ad47de493f9bda273c6f747358a82236c5cc465f802a003449f46398026005432f462f8022003c39a42e58c5e0b92125c24b05c918c6317863085c3092c318421b84360b822e6c5cd0c7126562e68f2c852b0a544ed40b5816a276a162ce6105891a4e6fc8692931b26545d2497794ca2e9a4b5c209131910062008ba6926f25dc5d245bf8e7e16fa48fc663123d)) (q (ReplayFast.packedGroup 6 0x2b742d38b9d17462b7439788ed13f90e1620e8ba715621aaa14dc8a7056100be2b3843d0ae500b61bf838511f1009632c8025005e00b405d8b99143a236c4f58675089d009614d84190536196450e88ef04fa27ac4898675004a2e9220ccb99017a16545d240258832106c2ca8735004a20745cf40278272009a4e0c139138129965d188c70e1a0d6c224429b8536244c32c8a1913c9293625584b28aa70fcc020855287c32e7c2a383e1079509fe532827e93930cbc1bc429b853e0a6c45f48278c12209a223c87f088d22fe45f8ba4934f0ccc49a48e5884623923bfcb99114e198c397433f867e1dfa4c7c4cb0666269a159c1590566050c0e8497595622e8a355c6ab174514a6489864286c713041b144e38cea2722209c1f703ea07c40f98a4d09c61ccc3a086630b3a0ae44ba8a7909960c8450e89eb0826198c2ce8001157a1a1c413441389d600e450281b1042e3cd476d8e53087a104c4208e2909c61ccc6e4824d016a384c70f8e351c96290c41087b90016186c17086630b3a28744f581c31f2e3d5c7e58ff50d1e34fc43c88db0d0e27d41618f25104e23dc33b898f11e616c44ff8fab06e616e42944a7989c61ccc26586630b3a0ae43a08139036200e40e38001157a2874413868713d525d65d0897504d2236c5cf4a4d8cc619d450e89ea940b00e45268515036525d62658595027228123d0c57d0cc61b6a0e9c3f703a51da632c89e4846b243c11a404d8c2a01322e9c17b06721da229dc4f90a7e14ea18dc5d30f420c6a463cab514f11ec64ba87b1118d2b0e5d3856516a214ac1048b9c957f2e8c5a888ed0bc90f5e0fa8474807f18ac5a8803e855b0f5c5d1421d855a087255dc1c911ce17a255bc4590006042a1a3c171074d0c8e19188e1068d139e2738ba691cb132c55b43a58aca2d242024173973a0e943118b510e2e05cc09281d10d5a239454e4ab786661dfa559c32f15610e56046839489cf19dc59185a889b7136c2738bb0825f071c2ca812e9423244c48489b1899601042c04255813218ac12a48d78cd20344067883e84a7094c29c4379968a235c63185b081e70dec1bc80f28b1b07fc5088f4c82c32e644d8862102c21632555c1f70f9e09b2237c41d146e0cbc5d0837508dd29d65d38a7509ed031e0638d3e8d970a943654a73914610e2535cba509c2108c25943498bbe2b741a445278abe149a532c0450d3509b615a826c94bb15dc5d846198c0a18642d24a538416083419e479f83de0a9c3cf45658aca2d4c5d14a4d8072206a447c43d02c62e7239dcb990c9a28741e3462d8e260d6a1a2c09906891506068862c87f30fe44474295852a37b405a824d1b922fd46f7452d8a5a2e9a293c73b174d08c6293823085c705b42a0417785c605da4efca731731265e55b8ba48b87080c2e1439194720e424aac4e112a925264a48ba49317192c555496f949a2e6241ac96f1749173e56d85ce8a4722945324405974e101429145ed8bda2e7236ac39d0da90c7639e831c80f702bc03d45c98b922e92164c2c9173109ee41a827a92bf07cc53546f1867e1bc2085c10b1e89235e46b8ba691e72e9c5a28b0891bf007400c81de8047008c00f81de9067010434146a785b220cc353475989f22c8c4e18838888f111c3ac81b68c071ab40e888e50ba109a65d0813904d112d63018ab284d313441344415974a10545f784b487530ea45d348cb898200a21d4c39f0751231e56a821890a7214c5cf47b7946e235a0c9c19303a11d265a8874883db07b422c473b8e761edc63d85b083cf288c27581e691871fc420a453b8a762e9a227cb9f060e113a1bac91312be0dd2432c9130fd91cb6361886488fb2e842a88ba105fe11f2316cba30e261cb452e858683a71324316416984c2074c0b44305881e073c0de8305149d042e7a387b9021523065cc84ed03a218842c6488f854a269c47c4759804e1d62429c2fb0799213e265876e90831efc5d3482b83ee1f643e784c517391ff6265882a8f93262c5ce47c7974e1efe3e38c7b0f7d16d63e78b230b691e8e59085a88f2f2e940c0843104dd1c2e5d284c1082e0dd236ac0830e15177620e826e83cf079c5ce45b394322d1447687308a3713044cb45199226277a285c2f704ea140e0458a1e894313e42a185b287f307bc15284808767242452943a1854e150c0fe88f2872b07f42a188148723232c420438d8fbe1e5a1a0cba70f922d1c1a04371946e2e821adcba315ba24c218ec7e106390d1e50c8432868b28641d9428b90a603f211aca1906e106e67a681fe833b268432140a3973a0b643ba407d8cea0a22031c4e1118d016e3fe81d0807f28741a3402b984a00ac5d084c30546166c1838b9e8057195c19d859b0a0600fc01586570a320f3433a8288807f00fc2cd8b9e809b0fe41ad403f8056195c3d184cb00fa0214045805b038e00e41ab8675051100ae0ce83a10f46132c2ee807d0a06142c28d85710aee15f4184802b05162e7c0428c090116016c0e3803906b200fc26580390116195c3ec88c3114603ec36a83910a2900fe5ce8277107600fc0ed865711061674583884f075500fe07d80630a2900ae0ce857d0cae132c2ee85190a06146c2b88577143e00fc05183450b362e7c02c804d04ee2e743ec802b003606e2015c277173a195c01588c301f500fe28d85030bba) (q (ReplayFast.packedGroup 6 0x43a0a7c0e70275028e05180e71aaa1f3c4c540a38f9e21ec5ce81ef02761724020816d101e2e642d08ba50d8a195c2cd8b9f0512280434580a3174209a4251814e81471c045918315014616aa407c7cf0cae203a291c0e70a463552362c185054e15f401286c4821f17244b5810f02751b9670987c310f6195c37246739ca60b8448c86731c25248e5ce8e29087a2b2248dc1010112036215fc9211bb6378c15f896b1c4e38d248cce29173a002c21e861a8e770264363873a921b002c710861686330c6406c458b9c4e2e74005861b0c2e162c7098e1e86931cf41a446eb8e7a15a21a4c8a70691170e00985c288871c4c221415d826e05722e2c41b038d0a2e04685430b89097612e8a2705151716100883880771bac15a8133039e0c6401d45798f3229442bc8530827f2b74110412f8d9e04ba07bc5430a7e2e7c4668ba0808f2e640e78319008e03da095c12b027e10c42e244398cc610e23c6c78d174d04de09b894c865b242419646b1973a1f0c45286b08f6737b46f788df0f661dda461cba50afa230a478c54306ca00ac211852e91ab15f455745f99456277444885f8902b023440a46d78dae2e7a3a6cb9f0dae288a397c95d10a5197639e874c8c4b2e6432e86250e5d234615284f28b6b2d142da48ad974a05c453548959236248c4a8469788621a5a444c6571129131615a84c48b2b1654382485191aa2e621a6cba7069a31f44dd48318fc2229c46844b9811a12e240fcb49073e16c2408c6d5093d02ee05d847e8a5b15945a28404865335ac6b487990db21212133c83104ce2e72165cfcb174a2e9c0fa8ff706520b2c20b852c8e4f2e94199872688bb117429c478d8846134a309cad9115a184a25ec4d90979129e5ce855f094d1d764af849e87af04cc1eb46d787e6106a01dc03b01b11b462ef88af13d101e63a380788d2b177c4de45bf921a16fa344c1011231184645786108c6b163c06c463395ba2e8a308c5df14421b5a2e4cddb0b2e2ac22b7ca81148513de3ed856f1c6a1684713444d8f1a2e8a1b2c4f7184a0d92216cba5103e30942e4406b826601ac11d43478032008447c42f38c2215820f6c87911122eca085c1ed02150b6e4768add12650a4e4768850845b2e7c1ce869482d710b40b542178c6618d44488efa842b20445cc4213842e084c5cc86630e35084e10b88f11aaa039c47b8dc9138e0a4c5d281710426228c32b8a0905b5084e70981fd03ea386c7298e271c6227fc7238e3d045a084c10a8dc9003a29443448ace842b085407c8531059e0d1c69f42db974a2b7c51e429391e2355407388f7138e376c1798dc905b62e9432b844d0e9e237c10a8ae110fa28241498ba115be1b42149c29306a60bca368cba50eba130c3688a7691e30a4c5d181f703ea1bda438c5df15ba1cf441e86d28d130ad42d1803b0d1120f651088e91342253235ecadd11e10bce0fa8b9c85270a4c0fa8b9c8527256c6e486bd1a7e0b0c47b89c710e21af469f82c303ee256c14987411ca627fc6e4854905e607d441e82db1bb605c45d248719aaa262416d8ddb02e22e9235ec95b174a05e40b88741152a35542ef88a303ee198c51088710c5619fc35e4a959bb6372407388f705b6271c22688df0e9e2a5410a4adb85860b6a4adc1fd15b607d40fb80e71aaa2e741618d3f12b527a631589bd944a1af24adca210bbe2294325886d12b61a3c33f89e9137a1af256dca091b9223dc4e38adb1bb60b6c22688df0e9e085410b8ae515be2e92572c8a30cae28f2570c8a317fe2b5a51ec2a914792b7e19b833914452b6e5048ba509c22b445d28339174a0cdc5114ad78cae28f2569c65712c92b465d284cb0961205e32b8a19102d28265048ba1082e2e92504cba508460d4c10bc1f51739085670981fd03ea386c7298b9d1c4e38c44ff8a091c8d06c610a821703611a2671e87e504261a22558cde31469271e0fe81f51ca6271a42dca3715611b9645186e485ab0ce442d42c7858e0b545d845af8b5e2e8249bc4ab126d22ee25588ba8873229c21c4acf9a7e0b3a566ca1911ce26922e5c9fb0b952b2671a8e4a958f29445044a0f8c22283a562cba70412134a111cb99115e088a55acded1bde1ebc3da8bb28eaf1ccc3ab4a798cfa26ca0a0c0ef028102de05b80b906421bbe17d86ee871b18241c6497f92260ccc3f5489991322e924abc6ad153905060788140903f207c5d2492f89f2270c1e64899866625fa40fc4e9066620d23c6c6ad05591e1e202892f173d1cd648783aa836f2e6407c85d50566253a037cb99143a229c547872f0bbe2444487862713be0d240e4406b80d601bc0db471f86f22e9a35bc3ab09690ee624084cb077228c40e7457391322e72205ca01081504de09b895683332e64452862b0331159e0e8871f0c46207a012c29f004a196450c89e512261d2a0b3cb9d114a18ac0b343ef94320fba269cba70abe1012189c54f09a50ac60a586b6852f0be41894025851e0a5c0128ba50ace15cc32c8ba1083a108c5cc88a705622e8a355c1c908ca0e422d3c78d0f0e21d22b9cba7174a196419d829f0ae62d145d186b88ae72e9c2b38b99083a16c43f087e30339159e5d2841d0cb202f405d849f084a2e9c5d1841915621f8c41f444f93aa074220dcb9f011a150c4294419974e1f8455842b185622e6450e87030d5a) (ReplayFast.packedGroup 6 0xa941504399942e1df4161439797421c0459a8acb0b5d00f601e81ce872709dc252438f9742103c222436f974617941bc880082ef05dc51a86930ca62b6a1a0c60703fd0c8e50a8a54859b2e6406c864b0d8e0d0212bca1902b909062b2855f0bc5089e53087290c2210f43fa41ff83fe2adc7a541c39732354c3dd8534823b28d40ec408b81160f3a034c7fd00d2125a048cba5146e2e9c113857d147228ec423815504820474048880f150a29fc50c8a5f03861acc5ce81570b32138c2af81f50b3a240415c89b50996166c5cf85430f1e0d1c0bd80390a2a220c0d94227823a2a1453f822714be1aca113c091101e28dc5d3822704ae07d4536425784ae394c0aa8e130c1e047477780911eae203c04c8fcb146e3fdc5d3841d1bb60a5430b8a190c5229b43138e291246157c269843d06de3554521852b0f0e2e7c7918f970dca0b9476d85891c36261c3398e31080e1ca47718ef70d7a18f417a8f351e7a3d3c45e84870cda07fc7a58f391e5228ac7818f0507260e5c1cc838f059a0b7423d4257823a2e9451b8ba7150a29fc0fe8a5f15061acc3ea8ba7052615f40f084230132189c3148b9905a6129c503422781322e9c3148b9d03ea2a6a0aac227101e0c8c0aa80cf147227c2113c227101e18a41914227946e2e9c5d2857d101e024404c841d173a157c169820904ae089c2954323823a2a1453f8a5f0d6509064898a19147228ec42389e4838718a452f86b2823b04745d284df083a10541998ba4823b047451c8a3b108e2aa20d7cad1062e1b3a08ec80f093628dc5d381f5146e2e9c5d2880f013215f40ab8a391476211c08e88671156202c105841d064606bc0bd8a1905fa22c45cf41af946e2e9c5d2880f012215f451c8a3b108e055c08e809910ce202c53f8a83150e2a142af88a910d2060c1588a19153627944f589af038606bc4a187950482150c5cf449b8c522e72120c9b70f4e0902191cba5174e02640f0857d02ae211c433832309be12c4265420b8416129a191c8ab067a228c5ce8a53094d047651c8a3b108e04744898a1913c904765d284df083a2232048ca8515062e6404883230d6502465cc8a85147629fc08e8a7f150e2e645d28a3710b62a144188a391476203c20e8090823b288441e4091974e19846208ba5066621dc24d89e5023a024243bcba506662b4242dcb99101e310453f8a85174a2e644188a3b083a20f41998414907b033c4d089d69063137c510893290470094150478f85fa207a048cba512b205c445380910f1d15862b087da90432e9c2be8ac4903f157c0fa88f0901f2a0c14947f794322792196ca1906591fd67138a148faf1f5c5d2456b973a228c2b547d78996208a3eacb9d0c520a4a3dfc9130666286409b47b78cae1f6443347a3973a38a421e8e310589039e0738a350d26194c53846e5829e378c34985c91b9229c2362c2c3142e165c6e440e58c1e0392087c54b0ac2185c3ed810e8a8303ac2a0417d829e05f235ecf111329173678885cc842f22dc10b4697916e3bf2339c821042d19764108efc8c2339244ff4295852a387a2cac2951c41002e14a800a816b02d470f4561816a38822a5c0b500150b3e167854a8a930b3c2b042c3859e38720bbc2c30a9104ee161813a81cf039c2a4402f82ee00ba2c5c81f174d15be4e48ba68a6f16545d2452381d620f20dbc0f1036d13de5598ba684431f5c3ea8220897b268455d423182ee08c2221c733113621dc4394181948e110a095c1810255128e25e8ba4887705d434b43c98f6e2e9a1a3c01f068d0e9e42d8ba687231e8c5d3438d964224ba1becb4515850de64638ba28577035c55041d38576074a1b2c379174d0d0621d8b9885630d945d341f183e20ac2191ca1d154d09364aa8ba4849702641494245904e1aaa117c90b0721081648483c8836328dc1a040e58c2e03920cec3370409043e521824a81cb15bc12540a38146372412680b5071a028c6e4824d016a010408782e10c62394c155837d0146043c1708e53055618c46e4824d008206745d2817909960e9c0d8822f094623dc0738d551aa602cc122864b0c220a846ed80e51bc6036451a83f30e9e1d0c49f8323173d128e0bc88a31b92093405a8e2109ee2e642ef875e86fb384c70f8a8111ee2e940bc84cb09e6206c1be438d92320b8431887db1ca62e946e4824d016a388447b82ab008205e426584f310360df626580e71aaa354c05982ab00820df42cd8b9f07e61a242948514833b2e9472982ab053a27045d0857d0f7e2e9a087c0a31b92093405a800b121a162c30b88f71c3e384c0878dc9049a02d448688f701ce355400586171c3e384c52c410f81ce35544578d530c961f0c0ce85230cba1cfc5d2857d174e28840878536833b16840bc8ba48147028c05a813b01ce35541c680a303390e364418733114e192c43542bf973a38a421e861a833b02d409d80e71aa6355414a8ddb033a2e9c4908ba4833b262c39988310fc60672087c0e7071a3552051c00b057e384c33986e5173a246431889231c42028c5d3810f17490afe70f861705c218c454089230946248c7298ba50afa043c7138e351c9638fc15f8d551aa6229433189210e6605e435e8ba30aaa108c3fa88bb04dd128e5d388c4857f2e940878e271c6a392c4918e3f01ce04ec15f8b990efe1fdc4c5410f8d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1361a9859b173e0134265804102e217745d38b9d00b610ac34186a880b705c426585dd174e2e6402d8c250afa190c33180411226244448784b113020ef202dcb990782166c5cf85dd174e0d343218b990cc6132c020817111da286448989a1012e135c2a9884f0dea09e446e8627166a0c244f9894f0c8a016a04bcb990cc6132c0b888ed1432244c4d0884f0dea09e4313894f110e25c44b681c4809b286416d85dd174e013404b87cb0f9a036c5cf87c3173a03ac36a82d908560fcc4c0867b02bd03ae4d086431731036e4d08a891551025e07585dd174e01342be80970dbe2864422841f01b62e7c1f9812717320ff40e4815511da17a4184876916a210cc4d28099029603da095c0f1021503de2158001038e0c245cf83f303ce03dc046812b029a0f2c11583e507be12ea0a5cb9f010618e41ce85010799049e5a889a10c520a4a04bc0eb01b617745d3804d024e30945cf887b173a1a9c21586d5012d049e2ee8ba710f615f421c8b98812f2e742af8097103d03ae06d85dd174e01342be88450d4209ac5ce855f01d62e7459c870110f61372075c1c901b6055438087370e2616ea06dc3530bba2e9c026857d108a049c3218b990856052c5cf83f307fa21ec5ce86a70daa06fc0a580eb01b506fe0e4867b02bf2e7c612831f0a12025a0a5c12714320e2c4f241278b36049c5a8841f134218a41494127921e036e5cf85dd174e036c5ce86d510f60134353842b184a07d40af814b024e089441d825b0aca092a0afcb9f07e60bf42e240db8bba2e9c026857d108a2e6433188270e59025e1cd8b9d03ea0bf4357814b044a0962026c5dd174e01341608170809b23b450c8095009a1f2c3e689a115ba2532026c09501b602544768a1905922a4c2658171012a1c044768a190bba2e9c489891110ca1c2c37a82790622253c026842b05b2025a026c6a11672132c380887b14322e6433186130cf21c2415981bf113a0ffc18484d7009a249c4b9815f07e90b265cf82c915ba253206dc0db17390e5e5cc866312dd0b26265804102e202544768a190bba2e9c48988650e161bd413c876f09ae1dec4a7896d13e625c41848b99072e198c0e288870566189c38489a0812f243c20e849f03c2268436185bb0e2a054c217849f0d22025c04085390a1a13320dfcb99037e147431082c8838b2e6444e85f7038a178a06dc65711da28642ee8ba7110225bc20f89a108561bcc2e580db0f2e2e7c0e482fd0ee619ec18f44bf8baa1b044f442d5860e0b5223dc94f18ee254a1fbc54914a9014602885d2843b12fc2a683f70439036e39c80da857f002c15f414d944605340e3426b8e021f0c422887b16721a8420f88470e5a1b6c306847b04d51b7e3e188a50f410ef61de859c8d531b541f983210dde071a351c70d0ead13760fa84dc8c3b35ac36f8d688a0716e42818bb28aff3bbc3a2857e84cf38fc1338e3c81e303bc07889388c0b006400d89628bf301fc1a745b5974e28dc2da457f949615b40544547973e080417e874c89ef1874302857e89bb183413583150dd911ee3fd87f288df23b43df443f96a218a414943fd8cce1fda1a6c095174a05c416042ad974e28dc2da429f94c2156a13fc5f91e5104766f1811c84bb2e745a886e88237151c21f4095812a195c205410d84121aa204acba3055a21f43c48ba70f9e195c439811b012a2e9c3e78657110a13da04acba3055a2e9c3e7847b173a2e8c3c482ad174e17845d287cf10fa0ff432b8873023611bc148829f174e1f3c1a68b9f060e130432b887d11da13dc1d38385168a0cec41382870d46182426e825d012a043413f447b874e2e82237c87d0f120ab45d387cf0cae21cc08d8ba3174e28642378364855b166c5d2878908f62e74156857d15ad0ab62eb878908f62e743e18ba316a21ba438e8ba502e22e7c0e88993055a1e541a98ba08f2b23b420b84c106ea293412b477b88562042354c2d10c3f0094150447b8cae1e2443e8a1908f621ac43687cb0f9a268435445dd8f9e027223dcba50afa00944a341c5838a278a02acb9f0a7a01521f1cf251495081632b820481fb3d141f18f4681533b8c23d4055973e0c1c07e851b119601540544559942e2982274c5590bf1048e5d187310c3d0486091812088f71a5c23d42ad974a252c4a284e90bba0ab2160cba508460b023adcba5082e1d6a1eac4e112b109e620e87ec8243048434d40fd973e0c1c29e83d480cf019c51940959732025408080fc82bf2e7c0af82788eeb0c843eb4247973a11cc3ba4243848e090c07a438f838e1b3c3bd4215914e08520decba1037a0e3a3c3cdc902ed0e666ed849b0a6a0e623a4c4170846282c5d042eb973a38a421e82ea83ff07fc7ce44c7887a131a2adc43d0e51155e2ad855717610d8618383608c8f107420789748a6f23a409b431f811a191a009c31f1739003e5d28013001e05d429b4047973202c402346e59226289c4f2465d9dc6197235ec64d10a91aa642c89e48d2705ec3d6466d944a1d22102ca010409194e77285588c0f195c06b80eb107d0a8e26182a287632d1c1d845e58cea27b22e4c549142a1e644e745af8d522e9a295cb9d13f21f220ebc1710996075a281cfbb15823ef2253c1770b923722252c2630a05126e6ed86e488f7292c35e88911ded105633188ee804f0a9401343cf82f2) (ReplayFast.packedGroup 6 0x11e20dcc5ef0b3a1cf44f289eb13421a1c19841a58e6622220b2cba70846150c292840507360e7426587d70d9e12cc190846102a904560048ba7173e07f408a8009174e15f40fe802502ca0b4c1e74165973e00245d380dd0afa07f42a18b9d06a6108c53a840507360e743f8826f08c2055450341159732192c5d3857d145e2e743c6806f1745044e7cb83fc801300245d240279a7e0f7c50a400981ba0f540048ba3146e2b7432b8b9f040a28644cc828513aa0cec03782db11da2d142498345004e2b745ce81ef11b20694001892d08e6132c409402793062b742d981a502ba175c487847b075614741ed853280133c947098d3f090e386c09d80b515020f543d18b9d087a38a471880271ca61ca42bf831105ca0f84203865701ba2e7c6ed8f35040a286419d83611db63d5c492827313d6243c7e58a0313ea0eac29988791106372426589b515b610ec7948f39071606e408982ef001222a4281811500561a4c3c740099f961b7400481810056045614182271f5625a2089ceef1c260bb43918f451e8e1ee42fe89cb090a0ec2013c6570646384c69f84871c3604ec05a8a8107aa1e8c77783f712123b6c4c38f25173a07bc06e8911121e0eac29385731202258c52580251f96244c169831105ca0f842038e291c6210f45cf8ddb1e6a0d8401383f7022600ac0cd411381ba195c1fb8911121e0eac2218555115231dc7778b9f1e4a0f545ce8e29121200940f785270ae624047098d3f090e386c09d80b515021e8c76d898712c6292c18882e507c2101c4f58a0313ea140c7ab898b1aaa165c7e582d31c6210f46ed83a7079e15d42bd81131f2e0c1c26a8304804f372401383cf15b63d5c7cb802b05ea0e9c7d5811501fe2adc39581ff117a3ce44d18f290cd628ac1648ef704363b8c1618a5505e2059450a432397321dfc45389bf1442195c3138925109627ac1d58a7882cb1ecc7e141158d6a273c191834c801316e428183730011044e7d58f3506c234fc17a834d14aa285429a8d6b1ad20eec08981150e5622f40b243f78cae09ca1eac0dd11461f641fb86710bde1cf41ea80dd11461f6426586570dba14021eac3d517451406420833b005606021fbc0dd06a6037432b833b0f8e00ac35c42319c2634fc2438e1b1c6208c407f8105111e0fda118ce13090e386c7188ddb15b6273c2e4823087ef14c41fb423184622b1c52a44dd9bb634fc40381b9077614d20f5ceef1db6121c70d8e310e523b8c77b8ddb145607ac194853484a3188435f869483733bbc709880703723d147a387b90bfa272c4e28485127e094221dceef1db63b8c77b8b9d087a38a470981ea850728dc14143df8e8615242e481050a6101ae7098ddb14aa1414118402782f20a942a884c300d6009a1e2c42f0fe10ec64e7825185d617ea013c179054a04e4013887f060907fe45e82ef173a0b4c7e58ba5100e07fc7d58477068a0b9c21d825105921fbc10d84c107620b0a1ddca510c3a042a0ffc8bd05de201c4b483df0cd60eec1648f97043607fc1e244a782861a6a0ffcfc308ee07fa1eac43f13422b745a48a19087e23b42538aa502b90a7e2ab88f0844f0b9c1ea414b844e137414f877d02950ede1db866b08ee3eaa27dc5310a9113461dd851681bb2e7c5d0855109a22e9c09c80dd1749134626887e30fc226841b644dd8ab6089a26ac65707de0cec14388ca89a32e945cf8ba1045609a2266c9a104ad0dde38b8add0bbe22bc1bb44a796922b744768717065e2a72244c5d71521089e7138e31173a1ca43d48226890f04ec25343df917a0bbc173896905923f0c1e2821a82cb2e8c7d5816507bd11762ca87da88b73ebc10d8fc5078910ee22d845c87cb101c1a6ceef1e6a3b8c2bf8ef706c20d3417a8f290c9228ac164860501e2086c08583e4815b287405643e785760f9a1d8cf97076110e60c282c087bb0bf453a43d987b20f745d84097973e0c1c1f9809687cf086c4b483e683ff3eac5d18fc31f8a3eec7de87531f5e12240ff404d8b3601345d08b9f0876286421c443b922624242a944398cae2792219cf3506990f7e32483de87ab0b241ea441f91da19b21ffc26b04350ff679483f586c23ce417a838b07e903de0ec80f687eb192445e879c87630ec417843e790c609aa1f2c72105850ec67e18f9d07610f8677786370ada19ca1a6c3611e720bd41a68649117a0f7e16489a307ab086c7e183c585e20b0a173c2e70cc90ef61738fb4876f121c33243b1890e3ed21c5cf3f1ea10d8679e863e869b3cf47a8431f8c1e186a188c54b0c2d002e0058616859f183c30b42c99fea13ea161cff507cd0aee7fb84fa85473fdc1db426b9fee0f9a06ac0d50a81096e20e874884b31dc45d3425387aa2e92125c2a3174108ae20b8646842b08545cc42258ca21c6210ec31f173d082e1d88ba283cf035c29141c58aea08720dfc253173906063d68ba482fb082c5ce414b82960b3a0afc18117450556100843a81a7034c15d414d8e821b8a0a5c1770585049e26a894e81ef05f451a40eb89a20d8206dc3c5155900265718008809b013440b409785ee1e9404483e080b72e6450e8906809b2e940268ba300b62e9c3e78b23070a16a42f98a41108e0cec4cb405b809a2e8c211805b143211e2026c5dd174e10b42ee804d0cae2e9c211805b1432279202dc913132d)) (q (ReplayFast.packedGroup 6 0x2e8c729859d148621e4441867d0d0e19cc2818dc91ad6101c0bb8e1b1c621ca40548ee305e6001c37c8abc800f35542a4899f09d23ca4182843302d23e5c185824d000d06ae0d681ab047900be5d3802f173e185459386410cae15144cd85c6805f2e8c5d387cf10fa0c541e38533053224941b6890f06e62e640178225174a13041838960844b2e9c59185af0cee295c112402f974e0c5414e836d121e0dcc6aa8b9907de3b6c32b8289140627d42cd8f25124a1f3c43e853305220a647ab8fcb078e38a45ce8fab174634fc5d08f9716460f0c1bf85270b5e19dc1cc8ddb090e2d0c59e8719044a372422e82bf15b62ad404c86ff149218c419687a3122e3ef42bc802f073d0a7618a8ba70f9e21f4299829d174a195c19d83851746137c56843c790fa195c44087ff0e7a20fa1e1cba70f9e2e8c5918ba50b52107451f8a410c9e0cec4cb43bd974a132c3678180862b2e9c53d8ba7174a195c19d87cf070a1d2a112c609044a0c5445a43b1831622fa08ac0190229088e2ec8222873f0f841f24399974e0e6459188930e021f4427381ef073e08921ccc399174d0ea64d0836c81ef03dc243438b86661e2a05ec0bd00a10bb65a882ec800f376c003437f974e0e2c2d84169917a0dfc17784d11f2e05a2113c78113bd05a67ce83bd044e0edc23b82c91f56116a0a2c14502d10e7e3048099062a0c3a1cccb490b160e7c1c5cc7b0b550dfe45e82ef12d2089a0b9c32f02e506c65d38b230361082e1058b9886e71f3c43e864b078626ca1a8cb9d0c4620942f6434d96a21c5c451856686632b7447689d50e1a1074296835a865b34fc2438399142e35ac6b487990db2273a191c8a315ad056e6f7874f0ec6056a185c6010b190c16495838a85e73cd41b04169826605a20b6ca1f07a22a8c1e6410d854a05b408642f1973a1f6437b42ed97462a9421042e7973a2e8c451871715ba056a142c2a5004a167a141cad503d9099e5cc8a1d0e05097e25589d48497092c5d08139174e2e845d28417101a2e7c2cd424b84be2e841258ba484bf09a42cd8b9e849724941b68735045508c621f83a884431f8c2d8420b8d8220620decba1098206f2095c6050255081e12f8ab8840b384c6aa80e71c3638c45cc8d3f040a1ca430880050b4629442a4420581ce386c69f8e310e52184413384fa83ff28c40f783f882df2e743ec8b9d114605ba0f5c0b50621070e260833306060dfc1af40d181a2033c32a858282e705cc0e441978c420f1a053cba1082e092c10380a7098604e429f81fd02f20a94223417391d6082a0b1c14d0819039669f80e4822b2e7416981ef003e00842b98beb0a5501ae69f81c2804f384c6aa8e271bb634fc6e48adb022a2e642438e1b1c622e7452a802702c61874035416589320742013ce131b92376c69f8adb004e121c70d8e3114aa1f9411841579732065c3128870822b28543be802682270d4c4518091044205ca072cb991aa61eec17940dd8cae172a004c59b0011019e399897a80ab0e6c1ce87f080132e940048b9f00aa019c5cc8ba71442192c2ef8a2f173a07d440f855f0f1a273427f86bb07d214a4143820480cf2e8c5cc864b00dd01560048ba701ba059402a81f506a62e7202ac009174e044c7ab8c2501ba05945d184771f522e7c32b8f251a7e04ec70980b5090e045472980e51502290c1f084071dde386c6ed8f3506a6286440b8b9d1c523b6c21e8e310e5215fc7718ef700aa0e6c1ce84ff13ca124c7e5891300ce00245d38a190cae27ac4fa8a031f963cd47928d3f0276384c05a8487022a394c0728a8114860f842038e1b02ca03741a98e291c622e7421e87290afe0d8440b8edb1eae3ea444183e91aaa07ac7948f39071622f40ff40679b922b6c21d8f2907ea3e5c18388cb0a361a345168067025d01561a98b9d174e205c5d188ed14323cd47ab84771f52195c5cf85431e4a0ac42b2835b0e1a0c2c4f284e305261cc47e58913134224e40ab8a2b0b3a3ca415c83f51f2e120402a411381ba05945d184771f522e7c0048ba70cae3c9469f813b1c2602d424381151ca603945408a4307c2101c2a18e1b1bb63cd41a98a19173a38a421e8e310e5215fc141839b073a27347ab8fcb050a220c5cf8009174e3f2c7ab89cd073a0e6c7928d3f0276384c05a8487150204547298a431c36059406e83531c5238c45ce843d0e5215fc50c8f35174611dc7d4865701ca0f8420389e506a2244c6aa87d703d6105c08942859b921b3c56d843b1e5227941fa89130eb63e5a0ffc2ef03fd0a0e5d188ed14322b745d382b10a4a159420e835b13aa0c2c091873102ba11bc496832d1342213c0f08039119105960048ba7022a05940fa8b9d037105965cf8009174e286479a86571e4a34fc09d8e13016a121c08a8e5301ca2a0452183e1080e03747778e1b139a3b6c0b28f5703722e74714843d103e157c718872909fe2794480857f1dc627ac24989631f96244c1b08ef7140627d45158f291e720e2c45e82ef0506207c1ce839b0572220c26589b50d9e281417e4283840a0d440ff8d551f56137423b82e70576086c13582f11f860ef47ce8f97060e232c1824205903e0e741cd84cb136a1b3c17e80390a2a03ea0ffcf351ca6002406e8f250e660d444bd8d551152226c26e850305ce0f9a0dcca190cae228c0dc8a191142) (q (ReplayFast.packedGroup 6 0x2e8c23780f3174a051c19981570782014c0128ba50afa0fcc155804108e222640418041143a0ccc0ed862f0bc20da427a81a3109d020e24f808308c209220d1c6270d55014e0ac846f174a051c029837c82b303cc52d8ba282af0dbc52d414797462e9402680f3114e198c2378ba70bbe288456e815702b21ccc5d1804d15ba03cc2ef81e7069228844538663151e0b6c47689a11302253c30c83430346051a0acc2ab008225ac27981590f560ecc159884f13e61db20abc04d15ba03cc01285df114e11bc1f98b9d0d62055c1bb87170ff21e443fe82ab0082246c21440f381e6083c5d38ba502d1083e0798b99016611bc5d3804d174a15f42198423173a1f0c451820f03c2084412484050132159450c856b159a0d4438886d3039222e4255826f02f1083e0798ba5174e15f435c80f308de2e942198b9d009a2e9c211857d1226304c19c833706421fc4107826f074a12ac4198b9d0f860d4450c817f11461ccc3c988b9044903ce5d38ba50afa2e8c1a0820908de2e6436a82a100a6127c296833305a602cc1d8839b052603cc46143b18dfa2e921becba70daa127c104857d11aa005c37d405380a618ba1b7cba5174e2e8420b83b086830a845ce8353174e2e8438342a197460a8439e83c10e2611bc5d38ba10a7a01345d18add174a0d042be841709822e740bf83fd133a0df447688a3024a0dba150c04d173211bc5d38ba5054204fc36a808d0a8623541cd872e86832e9422d8909088504fe50c8ba315ba2e740bf8a6d0bd61c5c55f89a1027e188c4c9834085432e9c5d28ba31432121450c8ba7174a15f45d180b308de25f41508ba7174a15f429e841706fa0daa150cba106a62e7410482d30daa158c15382a1078a1012242c9ef134229b44b5446f973e166a1d7c3531739036e1d780da88c31cec06c40df8106092406f80d887632e9c2be8ba10762096222dcba70afa130422182d50802244c1cd839d1319111e190851485672e642ef8a21122625fc44588e30565110e2198ba315ba2e9c104857d0982105c18384050aca23b412b443b8cb221545cc41b99e6a06e2219cba708462082122c3c10b7e0912210cba704121e32208cb9914422a32203cba70a8607f453a43fd973a03bc0828290837319cc0dc43f7974e0ff446b83f6865f10fc46b832e86c70d8c5d243ff922627921fec8d3174d08c646b823087f3166c5cf43f78fa615ba1facba502f20a121f7c2a502f2208a1c5cb9d05a60d1429c4257882e14f41c58a6504ad025604a896e83731e6c05481b887cf286400388ed13b629f409b41219432001c4768137024218244d043e5882e22fa1f0c87d119d0f7e5d284cb02e21bd21eec8830cae16f444b8a7287ab00944a341b98e5606e21e6c9a30629055e4518add02ad002e14a800a82d7150c0b583dc878f15642ad87f50c210f0e28981f105f90d3639583050b120d321cfc4910f49086650d85ce827b1d9410c41218242253c09e84a683271cc40c940f3813203ca16dca1905b5088e1118b9887171044269419797321afc0cb427f8ca609fa14ec58905390d0629b81d0865b268c33582bb043609ac18a832d1f7a1d4c1a0875086c326d43c742a3862a0a8c1ff434d9e4a2832198c47304ee26a20dcc8bd05de192415d81b904350bb679a82ec8373268c18a826a8297384c0a540f98afa06e2056c0f9021202b2189c3f1056e0c4a08ec49b029e0472196cfc5113d0a8e7e182a2862b3f0c44f430b9dca1a5a15dcfcb05750b267e582c885e71ef41b042ed8b9a0d82172c40706c10afe3de863a853b173431e418785720a9c434414b830e052a14cc33117450a463e1834c82e705cc5d1428583de0a120e1c1c30c15023e23a808e82d315f40b4425f85da2e8a11ec4df04bd08861108ba6830f03dc36240bd85ca0f82003c007017a0a445d18726817b02f411e8007174a195c53d8ba308460a4419d874a817b0a645ce8007017a2e940fa8ba30abe0a4400488f109c21e5c160818705f90a6614c8ba51746001c14e829102d10a760038291053208f45d187d9174a108c4d388a30bdd0a6611e8ba30532002453d829103360db214cc007174a0a445d182c102e10a4611e800700562e92138cb17167a2c5212ccba5174222fc0bd8976847b2e8c05e8ba5000e108c11e8b9d1042195c12c89650f961f3411d4259847a2e745d180bd174a001c32b881f07360e7450c89e512262e8c0038ba50846132c4cb86cf0012137c4ac423d800e2e8c13880bd174a108c11e874b02f20ce419b825904dd08f611e8007174609c4393800906450966211869913c20962138c007174a15f40dc424d8d9e2b4211ecba3174a001c26588ad0afa06e211dca1913422792112ca190e4a2e7412b81d111ce1f141a841eb8d9e23920d6c2750a1604cc11d40bb873a02ea0b2c165173d05a6211838a817b2e7c2cd402f9bda37bc0f18510800f001c0178657174e1f843f1883e805f2e644538a1d077e195c4df85df109619f44ef827080272e9c58b8b3d0b59001e5d18ba7005e092c3e38b9d124a195c139890f0756149c1f78edb050e0a242cd8f25173e2e9419d8007022a0a940f783b9001205444cb8013017a1092003cba7005e092c1bf8b3d13ea280c5a18ab51a7e04ec70980b50f8e248c0f586310cae2e9419d8fcb173a10f47148f571f56) (ReplayFast.packedGroup 6 0x2e642ea8ba311da288456e87eb02be253c33089a1028621420b0cba3168a23b451b8b991442177c2e8815f0d5a19840b04123974a15f40fc80ad17321934510812304162e741ea41238afa10e40038b4511da28dc5cc8a2102462b7400340ad974a15f40ff8209041a084420e8423044a2e7c4fd8b990c9a288410580ad04be0592112cb9d07a908465d28b9903fe2e7c104857d135a2192106c209174a2e8c2be843884132e942be8209041a108c4da8a06841b03ac5d14209973a2e642ef8a21072d07fe5cc8a21174a07fc5d2857d04122e642ef8a21072d08265ce83d483ff177c0ff857d084203ac5d141ff872e2e720fcc001001107765ce8b51069621220e9cb9d0fb208a20ddc41d084618cc4ea41a39732176c3af419d973a157c480419b974e1d641e441378666132c0ff4121899620ca032c00706660c32030c06500c208ca026c04d0001046e2a883710941017e3a3805f038d005647d8ad0801b2e6400a88a50019045e05c80d8820f041c1f680d881f715d40e9408183f224f203cc2b50082132c419881b088e03ea006c2a7001a01e40408099059901a615387fd00d2125c020812d0996111a086cba108fa0e3a077ca731739022610881e680bb001c476824b04f20f7c1f3844c8003195c0008b9f13f628644f540018cae001c02e8001174a15f408b405d974e0d9420e8a3704d100160f88ba5132e0ce43c7400181de000402e81fd000a2e94003802501120f3c07582d3026d03be5d38007174a0ab43e7838504d101765d28ba1082e09a2000c20914f6001402e8005021a21f40038add0782048453d8ba511da000427b87cd0d5a077412d832503ea1012000c00510fa001c56e83c102420b6c53d8ba50996286447689a10376046c0e485e506122334000819d01de07d411687310d9e068c2b2852d093a274434c405d9742066c02e4209973a0c8a0eec7790f0621ba0cecba50f1a08340ce410d800a001c56e82db046a27c2044c1fd174a009408683cf173a0b5c044419f8482120a08bc11715a5066e5d2840107360c1c2608417000e2b7447689130672066a077c00715ba28e4366844e800b067c00280ef01fe001c0828291173a195c10883f5044907465cc8a1d118100161fc819f000905665258a0d02b1067e0ee8ba50afa195c56987cd0f9608ea002cba50996195c43e81dd0666001c393824903ba1c9c5d284cb0cae21f4199800713a6067c3a08c5d135605343ad84af174208f410483f510ba2e641078403104e26cc50e82450d5a07440a9877911d6263c1208005047e0e8a104c73d0cae2b4c3e6823a833f077432b887d13a61c9c5d28333000e08940128179054a1c1c3a583f5126e0fbc24a8ba1083a2e6410789d511561f343f387e90d5a07440f384030412179c002856502a6263c0cf847304aa1022124cb9d0bd629b438b8b510ffe1f0c45183e10be226ac0a688eb0b2508fe2398254844b2b4c3e587cd0cae08ea108cb99114e099a107cb990c960a6a104c0070b7e06ea04ac10501fe13b45374089973228745d2809502e20b0202ecba51742105c2608071060e14f4220805d04b101565d2841700e2015404441e78c06001a0eec1dd000e16d438f841d04d107765d387cf000e2d144dd8b9e838b0c2c525865304fe0566176830502b1003e382817b001d055620282b5011a150c0aa41bb87821aaa0aac6fb025a08fc0aa400f801e25da0d8c57709ca093a0d7c4df066606ba0d1cba504de12bc19c849e833b2e943c683bd06721a420cdc6910a5a095a0a3ca1900a6195c4b2814708f105fe5d28431099d04fe0488a9c826f2e740d883c115ba1c5c45187c304ba04fc16d8a1914da23b45a880910392268409b86cd0acd056617a88bd0c92268c15d831504d6086a0abc67314860d4c22e41479222243c4c040f38e5622f44d180f30cd63ce415d8a0d04361814078826b0eee0c5209ac32109ad046e16d86b30979045e3e587cd047503ce19689a31f760edc151409d89ae0bec1de40979732198c0cc408995322e9a041cb990d8e0852038c3e51749014e2cd809700a602245cf8ba501060ccc012809700a61f3c26081c5013a08ac3f784e5055605e403840898bba2e82041c09700a60b6c04480f3012e014c3e7809d01062e82079c8b3152d0226026809701d62e945ce808907ee25aa044c04d012e03ac5d280530f9e02745d084c1045628644768b4515ba2e7c18384f10112112403680f306f20fcc02086570b320c1c40e835512260ed2079cb9d174a114422984550fde06741c540eb9732198c03740978b36014c1558041174a132c0bc8097173e195c07580b30f9e228c37384f310360fcc48d80f281d7195c38d80978b362e7c1558041174a05e42658097103613cc08b8b99109603aa08bcba50cae0fcc02082ab0166246c079c4cb14320cec2cc851481d72e64029837281072e7c32b80830aa6242413940978b36014c3e78ba5173a247c5cc82d312d62e8c04b8b9f0cae020c2a9890904e5025e5d085f30b7a0e62044c4c10c5e0b542f08a19112a0e22038c04107e62e8403880eb003e022404b811701b101c65d0830701d60bdc09a81bb03ba01c408d87a48107244c1b64053974a11bc0298433173a2e9c211857d01e6229c33185df144205e40cd826f0dc223840bf84ed13d1014e5d381590412)))) (q (q (ReplayFast.packedGroup 6 0x92c01a8b9e80cb071c0ed86b7039100360fe802b004a00341e7405f805600940068804807b166c5cf881f125200ac1ce803d03d5014e0a380008087196c48381c8807b0db40158037122624240fc859b173e207c1ce809c806f00ac1608170801b07f414782810b362e7c00682d7006e07e402983f3007a003416988c5173900f605381430082037a01bc00d05a600ce1258169075d00365cc8663051a22ac00683330086017a006cb990b360a0414788ab006e0b445ce8065006e01345cc8a210cc62e7c2a1802b03fa0e541f9800d082e0dd44f2400d974202b411685c3073a0c04019803d00190196003824b0246068c30381e103b9017e2cd88ab00be0b4416b8b9d03a62d2404b405f8cc628744f5827d0a5200ac02f8663173e0fcc146854300a600ac17885a100de04da02fcba3084624d4044868f10e5010e5cc8a210056001c125806506da099c0a08b4511da250435684370bc500de5cc8a210cc62e7c2a181f90efe085402983f3011a026403f80430b8600dc056805f174102263f087e3105101fe494841a80eb07dc0fa8bf903e62e9c1d38ba3000e0dfc270808905b201d433386690cee2a844308b9f09f2270c1f9842b09d610942fc885280eb02240fa8ba703ee0e9c5d1852702a21f1c16c81bf013213841bf800703e60a244928675085613ac212834f00ea01fc1c685a90cee1a2c2d2408983ea2e9c0f78b990cc628742cc8412810f2e745cc81670331020615a813310561a9447f40778fc21baa034c473056a0f5c0434057894a0ee2025c4c906b9010e36380d8806b1a8446b84ee806304a40e3402f8cae092c1078088805b104c5d34013973e0bf436b40098b362e7c0ec8def1bda0a940178035174a00040048031006a00bc5cf804b00ae00d4125802f146e2d1400081d900122e943a1874f002605a402181e680272e7c0178035009607dc1258a37168a07645d2800100120ccc26582a51bde37b43d787b50046237c42f85ad002613e458d88f9005a0c9c18084930b320d7a02bc7d9173900c65d381fd0a8615f41f788ab00ae15945a88699173a00c41a3865704ce10a202bc24b174a0ccc5d380570afa24dc0b48def0e861d3c0f3810500d22e9c5d2857d0e2e1d9c5ce83f50cae0742034c8ed1261015e20e82a88097092c5a2800103b200245d282a51bde37b408d804b03de0d1c214804306fd012e51b8b45066607645ce871706fe15f40b4893702b605ba021c1ef174a15f41fa865707de22ac13340358096165c0218b9f006a2e92025c069174e012c5cf808d00a600bc152826d17420f2427c83f31006015c40180a5071901a60258b9f00a60a940fe83f30419012e0298b9f0b2e37b45d28179006a012c14583a107360e742be814305fa02e40d381a9067a17041bd84ae80972e7c0178ded1bde1ed43d78597054a02345d28035008601a45d38a3700a6008c1e4819b002613e458d893b0172069c0d48077064e11e41f9891301b2012c28a4077974e0f2458d8a3700260c9c32b859880d32e9c51b8ba500ee024c26b83c9168a004c58d85b1064e217c2cc404383fa05845d34035811a014c1528ba108fa1544040865f071d00be5cf800707e62e7c003808d00a6165c152810d173e00bc0218035000e165c0118ded02c22e940bc8069173e00bc021803502c22e9408b800701f605e402982a5097204640468115016e001c02040b7820e1af45cc40698996010409080b7030a001c02084cb011a014c15280690d120d5c5cc864d0675061628a891306d904365d089b9010207ec0868ba4822f2e7c0178043006a2e745a4837f0fbe1f742328a1908f10456059843a80d30eb403b88390096045a01ac00700a62e8c6f681fd05160e841ce826d05fa06a40ca8ba1028600d45d24043805e001c0298b9f174637b45d381fd05160e841ce826d05fa06a40ca8ba102862e9401ac57d08460cfa017cba3173e08445cf8007011a014c5d182a503c637bc6f681e9005e07f42a18ba501f60a7c1f6820a805f06145cf800700a62e8c1528def1bda07a40b081b9097200bc4208184805f00bc252811504c61e7c2a78b99025a069c0ca804304122e92017c007173e0fcc2cb8b9f000e06e45d28ba3136a05e40ef808d00d237bc6f681e9173e001c0c281610372014c15284b9174a2e8c4da80fb02f2077c04681e303fe15ec01783d907a60be405c827d1732257c01a810680d301a44d880b708ce244c2c2847884232e9c203857d174908365cf8543011a082e10e83d1014a015e02b81de84130234152811907da036435e80b682330a946f78ded03d200bc163857b0c3d010e0038ba30232010c163830e83ff16845cc866310a906e60c28841173905860fb81ef02c20dfa0c2cb9f000e02340298597054a2e844dc808103f604345d24165814a08720b0cb49173901565d3805508423e5c7d481b882bf244c50c847881df07dc0fe81f501dd02b60a1800702be2d445d281f9030a23b42be816102862e942be81f9015a10bc21882e282c305840b2843913b5059621f870f0e2a13320b0c4ab04dd057e5ce80ad174a15f41fa414380a60a9c0fe80ad01662e940a18543011a0a2c0af86570815057e02084cb07e60c842c086890075050e5cf859a815b050c5ce8ba5015a108c2be89b5140d050e5cc86630e3502b6056860702c2) (q (ReplayFast.packedGroup 6 0xd4a06ac543102903462c48a68817b3cd406840ab82720ad447e883680b302341f980d880971cac45e8012806722f416f8012805303e47d48ba300a610f42be8e531eae384c714831f0b363cd406a8d3f049603cc40b80331db6290c05e80290afa014c2cd8b9f01aa205c32b81f9049634fc5d188ed1432150c0fa81771b92132c252806708d22b7422b87850f122e646aa8931129a11ec07b85651226294423181cf00fa141c40940298192005c7cb8053173e286432b81f90156130440b81f5184a04e40b88949009607d41838a4f0982124c014404b839607040da803907860164025812e8157244c4f240298a36207401480ab035503562cd881701b5005e77789871e4a15fc3aa80cd002e0bd430280f10216035206dc053173e023450c854303ea15c42bb80410cae287c13b884f12262792009cfa917462e847cb84770025010e0218b9881a30afc179858907c503367928f3505c9032e484827281932e7471484c6816f1a7c0044037973e0a2c17e8037038d00263948a551ca6002450a40a1856a04b422f4093914a2284437408b973e166a040c041056a2e7c008808d07e60a2c31a407b8e1a23b4552835b01221daa039c0070e1a2b741258aa511da0a64296813e809b01342cd8b9f0a86205c32b84cb143215c42bb81f5143e09dc1ac891313c9012e0b884c3027207542a1852105fe127c19b869d03ae028440b807300961244066808b039d012e24f804b07e2136c4a4404b898605c4025835f09b6032c52e84b680e70fac064835e80b305c402685430406021450f807b082e130c09c8685060e01cc02c407b809a150c1018093010a07845d0865703ae01ec265856502e219d447689e712262684129862c80f705b45ce835301f202da039c07313b100de101807b015e02142a180370075005e79280d0802719241e680ac801f02340408ba680072e9420b8003001d00460088017002502b606d80ad0591045e0c78192822b0ffc258410d83ea000c0aa40df815e037a084c24d1749029e06b80a6805b07bc016404b8ae2012a083c2dd036100060008204804f000401341058846000c410405780ae1062081c06f11e503fe6ed85350295036e06d821a81f7051c00040f58002384c69f813b016903ce00384770495036e161800304d50156001805481af2d245d340d5800603ca068c00302b1033e00181c48173000c06d40b7800605aa056c0030575029e1238ba6814b2aac5d3409d80061e3204bc0030595024e00182b08113000c2694087868a2e9a03fc9c3174d01de00188c880df29145d340698fc62e9a032ca37174d017e5208ba680bb000c2924057948e2e9a027c7e1174d00f621881f0806704ec2b08923090e02d40268e12805703fc08486a28007000c5d240198b1e0c62001c00300322e743ec8b490065006600c842d005500de0b283d08057006432b8037174600ac50c89e5122605c421a4037806e000c5ce8b490cae181c19788d7087e210c149836b039202640f28019051219d44bc807f173e10ac5118984806f00640018b9d0056001c01b843f0b66057c02e40198032092a019cb990cc6021a00cc0330032132c0018b9d0056195c481833b030100660198003173a2e8c32b890311461f645a48a370e2e00f415a80190082132c0d982e715ba122201ec003173a00cc4518b490056001c0fc833309961c5c536872702c61eda019c003006605e402f4033806607e200cc003118a2e72006c05303ea075c5088068800700f40018607001a092c32b8018806b1b6c36e8078805f2e6445389be80332e8c56e8a3705b62a2c10c899905120eac58b8a9f0b3a27d40f64003805e0ccc02981f5001a00f45d1824b146e195c0158543094a132c0bf8019000600d40f080cf01ae1f8c48282710b3a2c6c15c848114c60bdc180804f10f208642cc882d123a284c19383db0f61013e19a82fd093e299a01ac03d1746003410c8b45049628dc32b8035045e166450080d10d56047c4828a1304e2167414180d4806b195c01a8019041e000c265802b062600f45d18b45066607d432b87410e7a1cfc49a814d081a12bc25185830a1e05cc0a984e500dd00d601a87e11322013a017c59b173d006600c8333005605fc2658313007a2e8c5a281f5049628dc32b80770e821cf439f8935029a12bc251850f085e2754272802f03ce015c11786ab03c2019202bc98f00ae10340b9815300dd01de01e800d1746195c1258219168a28dc03b87e30fc200d203bc271105e16742f789911636060c0278599105a247448a8a13064e0f6c56a813d0b0d01be41d847304ca0fac51840578fc612d2027c0530cae07d42a184a506660a1c1dc40358cae08ea00cc02b003200d45cc86f1066624d428f875c806b00d44898414806b014c0fa80350a86215c023c3f3008d00d632b8b9f13f628744f54019801a195c00c80770ad21f8c11d401980a6195c0fa80350a860064513884d0dca27ac33a804680332e6401a86d500a6150c0fa801905160ad42468a630de20cf417e842f052d011e15a8056803300ac01e8ba30cae014c01a8b990daa150c0fa8019003600740278103008e127c0448019003a006c0238b990206013c006803d174600d417e81e500de0d1407a40898a5e090c11c821f030e0c743f1823a80df195c45588670fc608ea01ac03d1746) (ReplayFast.packedGroup 6 0xa4002403185820a64296815d10c900ae004842c801700245d2824b06a603e416040098496012c00483531739002603981211db6000400481f9070e014c7098ddb00160a5469f8487150218c45d2805900a23cd421e804b1eae00ac0188ba5001207e41998071020e195c5d28c250ae2014c2a181f502420ccc18385ff09b204e45278207007a213c28d80450cea0fac132808e80573e5c17a8013117a00ac729857d07e900ae0908edb0002014c70980091a7e012c0158d550496166c1a98f251c5200da039c59b173d0166521811e80a319cc32e80bc809700c40048ba503f20ccc21184df15a100ee5cf8f2301520342018c00900621d04025803b0b362e7a025c007173a2d4412580911146286456e811300f6049408b85f4807700240188ba503f2137c2118333062e207c1ce810880632e940158d5500a6384c6ed800b02423b6c14a80091a7e121c540863103f20e1c000824b1eae00c472986571486055c32e817b02ea28642cd8353173e3c945ce8e2905fa10f40fa81071e6a02f401b88bd05de004c04b84170ae2013201bcddb052a121c5408a4301520c14395827f0776283a018cba5049607f42be818b031a00c42a182fd00ee02ec1a98b9c8063166c5cf402b8012001c0fc8ba50056394c69f803b020e00c4001c1f9006e000c2cd8b9e806f166c7cb81f902421c9c7d48edb0002014c7098ddb052a34fc2438a811486197400586310ce6229c00380270c9a0e1c079824b1eae2e7c79285430152033c2528f35017a0bd404482510532004c4e788bd05d61cac56d84591b921ccc18d403182423b6c00080531c26376c14a84871502290c32e800b0c6219cc013864d143a2e9419983871eae15c461288db173e3c942658543131e02a42528f35017a01347cb82f50062014c2a18f5707060e040d68275055e287c5d8808501fa00dc0254031909e014401c830105f6302419881cf14c6287c0d08085006101465d28121143a0ccc24982e8809b04845d280530a86132c1998139060e081c225803d09260ba201ec39f0a1500ee0048066806f06bc5d2402b8012019c5d2857d07e9009e0fb81f50ded00960908ba509820fec1f982d501b60bf2011c29d0199002600480248023014c5cf801100450096012859b174a04840298b9f0102150c04683f317ae26c406c803a804b014c5d28913066e0ce406e8b9f00470fcc01b400980a60404040859a800300045cf859a800300ac6aa80251b92039c0908ba50996084c5cc80531c2600046ed8a71007a00240158d55004a37240008ddb14e22e6402981210a86039c1098ba51c2612940268e53078e008c3a181df0af20c0407f8d3f05161b5409a40099c4e009c00480b7056a01041f9828b01aa394c09687e511a214542be83cf01be0c82026cba500562e642be80f0807b384c5ce8e29087a02da000c02b1aaa00946e480e700a6384c01e80c9007a00042cd802b17322e9402983f30856004401b4001804a00ac6e480010112389a01ec025042600ac5cc8ba51ca604b42be82d7079d009632b8059004a06940288eef007a014c709802b1aaa053c05a831102423b6c0128e5305c22e645d28b9d124603245218673130e01cc02086d5011a0fcc215804d093e0432039c053173a3cd45cc82d90cae220c0778d551eae34fc2cd80f71e4a0eec1948a4b0f361cac45e82ef01062e9412581bb00e6001401440838af206742408463028a004c15b855d0916044202ccb9f13f60a22028c42d007b014c709802b1aaa0094729849b01920692012c02b17322e94125857d0b3600f40bc83f5004a1b2c16b81f90e4e0eba01ec02b17322e7c1f980b300a600445d2857d03fa0f3c040803701c2174a015c663007a00ac50e8ba500a60ad4020859b173e00441f980590106038c2e98036807b00ac3dd80071a7e28745d280531c26166c4768b9f12fe019c21e80891c52022c01e80930d3e29544a3811b01c900f65d280531c26394c064848701ee00f46a980510fda0bf423f849e8127121c4a3408b9a7e2e940298e130afa394c1f487870191019e003841f173900ae50e824b0bbe00ac5ce8353115e019c0038095097e2b744768b510e2e02444ab406780562e7438d8ba504960d4c21186d10c5602cc05780b100ce2e9407c8b9c80cf024c5d2824b06a6108c5cf80110a8e0e940508acd07b900ae044806700a6384c09680c9143a2e940458067114e014c709812d0192177c50e8ba515ba23b44bf80e9018e030405f80c30056354c029808111b500ae4768add00a607d45d2812101ce126c6e484cb085a1314015812706b103a60fa8ba50496121c0958171007a132c4a78253005212b413c8835085e07342c784f50d9227f2045cba3084604bc5d280e901da02c40be878f011504be6a9849b02e213842658114812719fc34089ad0a3224d40494089974a092c1a9842303ea166c07c8089173d019e01288a700a6384c09680c91a7e05dc6e48066825b0094729412b890e10b2094cba502420ccc0298543008d048e5cc8a1d032d048632b840a823f394c08dc1f50afa0b4c1f74119869a04ac39540f182f20a12004ce130d3e00241e38e3d1c7e237c3a7827a81432e94050877481b715dc029853f040204c423a8393038612a42138028807f00fc44b40d983ea2e7410182010642004407c824b077a))) (q (ReplayFast.packedGroup 5 0x13840a8801d0072001c293846b000a10741f98037173d005e5d1801700722e8426083030b361f0411580c50889005e00383f30b362e7a002c00708d6026c20e8037000a13e400b83cb018a027c236401d804200745d083030379010e0038ba513ca166448989b0800f001c125800b0002010c01983a880030004195400f8002003a025c00101ad011e0008230808b00041bf40438002088201fc001014d00f600080a4807300041d3403780020e42019c00100ad00b6000802c806300043e3402b8002034a014c0010cdd009e0008840804b000408140238002021a00bc00100fd005600085b080270004037401180020d9a006c00100d1002e00080648013000402f4005800216a2001c04f0003166c0028b990cc62e7c2a18005173228745d2824b00060fcc0008027114e086400580051732000401380090006014c5cf8543143a2e940908047173a1bdc111803e80172a3c07582db0bbe1c6c56e88ed042a1044487822700b6010c5ce894f036e1ab43598713001a1dac43a8757167e02744b389eb031216da000c009174a2e8c211800109be002c0fb81fd03ea2e7400a400b800a002c38d8b9c801700040018b9f025100060028b9900062e7c0298ba51746229c7d581211db6028c79a8e131aa6053c05a8a1d0002092c7ab8eef0bbe1c6c2088b9d124607d42af881f020a027435d802509fe394c4b18f970d6a290c31b8016801300145cc8a1d12262792001c00517322e940038023000a048c0298b9f0a8600245cc8007004e12944e780130022002c21e8e131aa6053c05a831102423b6c69f87bb01ee2a0431880f31e4a00045d28f57114e083c001824b0d5a10740028b99004e28745d288350b4e018c0e684ab0b22067c12d40039bb607e4001806b131e394c2ac810b058a0152011c91306662a3a009c011173e00145cc8007004e150c02e839b073a1f5a008cb9f0012002c0298e13000a354c0a780b50622048476d8d3f17321eec07b8a810c62001c0138f251e6a28740008ba51eae15f42b88c250aee00a47298387041e290c028898f009a02a40858f970e560bd445e8012801700145cc8007004e014c2a18a1d174a0484211881f013a0e6c1ce85710aee13fc1f4815f0926132c1b086cf007228143b7835717c609dc05c8236801300140338b98800b23d40028ba5001210ac008400580122e940b880531c2603d41678f3500022e940908edb1eae002c5ce89230c6200ac777859b0eaa3c940028c25082e108c7cb83f51ca6290c339865d0afe008c08c8032800b00ac2cd8b9f000e23b456e8a190012002c5ce81f5049600c4015859b173e002c0048b9d174a) (q (ReplayFast.packedGroup 4 0x2e747cb88a7101235540f7814f023a394c79a8a43021e03242c489f7042e3b6c3cd803b05be1924056831513463d5c45e400d801e2e6448081ef03e601f45148034800b001c0088ba1000601140258b9d0aca007c5d2800d00162e8c0078b99120207bc0f9800510ce1d0415e80cb00f1003e0088ba1000601140258b9d0aca2e9451085df0d761664016400d800e003a001c657001a000c4d082728027135c17d80188023166c0038b9f174a00f41158011000e2e7c2a8808d00a602aa008cb9f173a009c134400583ee07bc36d400180022e740028031174100165d280050cae0cea002c00500022e740258011002a004c0234005974a2e8c270817106c500060008003001a195c50c88288003195c003800105720a9c2ce4001974a00845d0807500422e84018803300422e840228007004a2e7c1f9808d003a00040a88ba5000a06fc01f804909fa02640eb8733002e1dfa019c6a705b22e6450e80070d1e0efa012ca190a8900860008ba5081e13042708a1902e2045200ecba5000213842b280151432149c20e8ba10982195c0b8811480032e8c01c8000802f001c25d80b3091d00065d1859b000e2e8429d8ba509822e7c18383f300660094115806d0f82211c222833b0002232c50c8598800300043b0836a800b001c5d28017174a) (ReplayFast.packedGroup 3 0x445d0800100622e72000c001173e166a000c657000a001c15a8ba5011a00040018011174200e450c83f3019609cc5d18043122626d40208012800b001c01786810511000607d800700222e8400f801b0322000c5d280450aca012c5ce82610002001c0088ba1000601140258565011a195c00288ab18ba061c004800b00461a9403081be8013001c0088ba1000601140258b9d0cae00144538b990aca2e8c48081ef0b3a1a3c1444001973e00a401b802b174600240a48847001a000c0088ba1173e00ac01b8009108e00a47d58f230002376c70982951246))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000080080002000000000000000044020000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000080080002000000000000000044020000020200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000080080002000000000000000044020000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 77, 86, 90, 157, 175, 187, 207, 210, 215, 219, 234, 250] 0x400040008848000080080002000000000000000044020000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j13.mp hpred)
