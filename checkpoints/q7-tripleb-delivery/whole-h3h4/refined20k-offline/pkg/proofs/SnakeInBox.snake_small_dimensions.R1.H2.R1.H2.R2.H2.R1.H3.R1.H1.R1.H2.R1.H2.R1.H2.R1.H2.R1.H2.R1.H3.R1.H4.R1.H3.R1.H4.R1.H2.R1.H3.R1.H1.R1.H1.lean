import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1025fd260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1be36c678cb)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x117e2826c)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2023c4768d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1c22844e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x6704e)) (.fork (leaf 0x16a2744a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13b846)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da394668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2844f81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x10815d) (leaf 0x1328b4)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14224446889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xed5d3254)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb5563234)) (leaf 0x1da2f4568ab)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11fe38270)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e638c59873)) (.fork (leaf 0x1922a444809) (leaf 0x146685508))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe0dba372)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x17e2dc4f897)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13583a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x15222414809)) (.fork (leaf 0x1422644b889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f88e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 13 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfa1d432835) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd159b244)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x131832)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe95cb252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xb155b2b4)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11be3026e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63dc798e3)) (.fork (leaf 0x14624c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdedb624c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619431843) (leaf 0x110619268)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11e88c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13c8c8)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 0 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x106a0b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x105145) (leaf 0xd85a9248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10ae0e264)) (leaf 0x1151d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023fc60881)) (.fork (leaf 0x16625449883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf0dda256)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13a844)) (leaf 0x2023846c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19626c45883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe3dc037e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xda19422825) (leaf 0x114e22442)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xff5f725e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x120890)) (leaf 0x1722d459835)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13365f4bc)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 40 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c72869)) (.fork (leaf 0xea1cc32835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xcf597242)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e81d) (leaf 0x150870))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1035ff260)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19a2b44680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe7dc8250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d239c728e3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x2022043c841) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb2362)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xde1ac33863)) (.fork (leaf 0x16629451883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10e615428)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12d8aa)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xc05792f0)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12964b276)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc33837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd65a5348)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1722d41c835)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1538f6))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x109e0c264)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1a228448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeedd63aa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11b806)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x121e3c272)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13623c45883) (leaf 0x148689288))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe2dbe37a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17e2dc578a7)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x113e2043e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc758730c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x13165b27a)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1111e9)) (.fork (leaf 0xf21dc33857) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd2d9e33a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x105e04406)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x112a23)) (.fork (leaf 0x12223c46889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xeb5cf252)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb355f2bc)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11de34270)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f63cc71873)) (.fork (leaf 0x15224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdfdb836e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11161b268)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xfadee25c)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xc3d802fe)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12d653278)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021e43a859) (leaf 0x13f677282))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12581a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844e899) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x10c611266)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x87)) (.fork (leaf 0x1a62cc49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x125643484)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744688b) (leaf 0x1458da))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1368bc)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1005f93f0)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcb58f240)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d439835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xce595242)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1422741081d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x102dfe260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xe75c7250)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x118e2a26c)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3b83f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdc5b1360)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e821) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf5de4258)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x128649276)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3945686d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd5da4246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e26c4781f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x10960b264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1a224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee5d5254)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb6565234)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1398c2)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe25bd24e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x17a2d4568a5)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0xd219431845) (leaf 0x11361f26a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc39857) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd1d9c336)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105603262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xea5cd252)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb255d2b8)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x138840)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18628c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b736c)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x110e1a268)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x12e82c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc357f23c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12c651278)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1021e43b869) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd95ab248)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xba16c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x133836)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x85)) (.fork (leaf 0x16626c49883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf1ddc256)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba56d236)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124e42274)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe45c1380)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x115623444)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13e25c0f817)) (.fork (leaf 0x13e2744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xffdf825e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xca58d240)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x133e604be)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1d439835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x122894)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744a81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x103e00260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x129822)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ee3cc738e3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11ae2e26e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023c440871)) (.fork (leaf 0x16629c51883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1348b8)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b866))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf7de825a)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc157b2f4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12a64d276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1121ed)) (.fork (leaf 0xee19c2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x124898)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10a60d264)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x340580a012223846010) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12b8a6)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x122e3e272)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19623c45883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe35bf37c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee39c5b8a7)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x114621440)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722844c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc8589310)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x132e5e27c)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc39857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x123896)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4b81f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x106e06262)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16224447889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12a8a4)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb4561234)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11ee36270)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f63cc59873)) (.fork (leaf 0x15226444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe05b9370)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x111e1c268)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc4d82302)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13d84a)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023c4778d1)) (.fork (leaf 0x102a03) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdb5af24a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1422744c821) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10ce12422)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5b036)) (.fork (leaf 0x13a2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x107151) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x126645274)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee39c6b8c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11762726c)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1308b0)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x121812)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf21d439865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xcdd94242)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1025fd3f8)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ba36c6a8d3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x11862926c)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1021fc3b86f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdc5b124a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x20238440861)) (.fork (leaf 0x14227448821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10de14266)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11d88a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13b8c6)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3946686d)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd55a3246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e26c4b81f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x10c15d) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16224446889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeddd4254)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb5d64234)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x139842)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e634c59873)) (.fork (leaf 0x11e23445883) (leaf 0x144858))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12789e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x14227c4e89b)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1358ba)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19222424809)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc658523e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d432835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd1d9c244)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1318b2)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe9dcc252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11c63126e)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63dc79873)) (.fork (leaf 0x18624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdf5b724c)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc4087f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619431823) (leaf 0x110619430)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc2d7e23c)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12be50278)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e43b875) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd8daa248)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xde19c27847)) (.fork (leaf 0x1822844f89d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x5)) (.fork (leaf 0x13625c49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf15db256)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb9d6c236)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13a8c4)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1962ac45883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe45c124e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11562326a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbe15c0f817)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xff5f73ec)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc9d8c240)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x133e6027c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d439865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x122814)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x15a29416825)) (.fork (leaf 0x13a2544681d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1035ff3fc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15e2444788b) (leaf 0x14685c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xe7dc838e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea3cc728e3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11a62d26e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63d479873)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdd5b324a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xee1cc33863)) (.fork (leaf 0x1c629451883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619431843) (leaf 0x134838)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf75e725a)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x129e4c276)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0xfe1dc2b837) (leaf 0x141852))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x124818)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be27c4b81f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x109e0c416)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1a22c448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12b826)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xb7d68236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12263d272)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15623c45883) (leaf 0x148689510))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe35bf24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1de39c578a7)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x11462126a)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xc7d8830e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13e84c)) (leaf 0x1d239c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123816)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x106605262)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x14224447889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x12a824)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11a804)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11e635270)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f63cc69873)) (.fork (leaf 0x19224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe05b924c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11161b434)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xfb5ef25c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc4581300)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c5786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x142854))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12589a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844e899) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5602c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a864))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbcd722e2)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x125e44274)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2744688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1de39c678c7)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x116e2626c)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b62744d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x130830)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xcbd9031e)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d439835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xced96242)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x102dfe3fa)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19a2744680d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe75c738c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63cc6d8d3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x13783e)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xdcdb224a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc32863)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10e615266)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x79072)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12d82a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbfd782ee)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x128e4a276)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x13be70280))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e25c4781f) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10960b414)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16228448889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee5d53a8)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12163b272)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15623445883) (leaf 0x147e88288))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe2dbe24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1da394568a5)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x113e2026a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf23e2)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc758723e)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x108a0f) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0xf21dc39837) (leaf 0x1408d0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x105e04262)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xeadce252)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1388c0)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdfdb824c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e8ac)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xc357f2fc)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12ce52278)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021e43b859) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd9dac248)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x15587a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1338b6)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x7)) (.fork (leaf 0x1a626c49883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf25dd256)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbbd702de)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x125643274)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2444688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x128820)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da394668c5)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13683c)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xee15c1b817)) (.fork (leaf 0x13e2744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xffdf83ee)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcad8e240)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21d432835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd0d9a244)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x103e003fe)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1298a2)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb0d5a2b2)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11b62f26e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x18622c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12681c)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x2023e440879)) (.fork (leaf 0x1662ac51883) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10fe18268)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2744a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf85e925a)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11e80c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13c848)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd7da8248)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e899) (leaf 0x154878))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10a60d418)) (leaf 0x3a43c86d0d61a630849052)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12e25449883) (leaf 0x149862))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf05d9256)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb8d6a236)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12363f272)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15626c45883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe3dc024e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622bc568ab)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x114e2226a)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22844c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x120810)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x13365f27c)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xee1cc33857) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd45a1246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4781f) (leaf 0x152874))) (.fork (.fork (leaf 0x10615d) (leaf 0x107607262)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xecdd2254)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb4d62234)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11f637270)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e638c69873)) (.fork (leaf 0x19226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe0dba24c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea3545a895)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x111e1c436)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1322240c809)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f80e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13d8ca)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021f42e83d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb024a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844e891) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10d613266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x5d03a)) (.fork (leaf 0x1aa2644a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x126e46274)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2744888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1a233c668cb)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11762744c)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x101dfc260)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x121892)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13f84e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb34146445988861d0422bc75f05251156131828c88a7171c4b585c088a3036c06e8290889f24a4300444d88460fda225c671100a1f7a224c3f705930b24163828c837722f40dd8911036d11161a787c11189110e461873d04721d02155c2a505560a4221fcd4d1ab90d761ae8bae887b0d745d6443b86ba2eaa21cc35d175110de1ae8ba685db0bb4562443585da2b0a219c2ed158110c61768abe88530bb455e42fd85fa2ada213c2fd1569106e17e8ab288330bf455843ed85fa2aba18ec31d15310fae18e8a9687d30c7454a43e7863a2a4a1eec31d15210ec60058a88875f0cec51a43ad867628ca1d4c33b14610e7e19d8a2e872b04745094327864e280a1c9c32714010cc619889f4867b0cc44f9431793ca0cf418b89d687230cf44e9438f91021334300438d91161a0c3f943898e2a1c7c196830286e7171c4ad85c486df0b0c146436d8ade17121b5c8c107b6091414b43698b92156c2da436797822f0c123c685048e23021aecba300022e921a3c6230c4a189c31482930e021c144694045918200dc14f804501a10d0645e820f0af2185a01ac0cd006a034a199c8bb0b6a25542d9432394162834190c4cf11850c7654682b3151d0bf6555857b15590be654d890b15390bb655c82bb1575028605088be823f29e453b8905149d02f605e8a628017002c5398a6305c6002c18f833b14e6047c5128a35148e002c19d811d14e6047c53a8a5b14ba293c5218a330682288a171ca39120628ea08fca63143623d450e400b868e047c19d8a37063e28a41998a19064e282417c82ed05fa0c7419082e30016356c6ac89988017002c4d342e385c626d2190c321137d0c7618e89cc85fb0bf44ee42ed85da27b217cc32313f5047e19d831f023a0c9c1988a4b149a28e451d8a35144a289c50d8a15140627d41ae831705f227544eb89d1138a047c4e1435d93ca03044ef434786760c7c08e8a5f14c2293c19f8a47146a289c1a0ca13141623bc506433f949e28e447e8a3a867b0cf44e0829513850cf617c89c4867728ac15a8a2c863f04741998a16823b0cec19e831f062e0be44f389e913c227544eb89d1138a04744e1433d866227da19dc32714090cce1998331064627e2199c327140d0cc64f7800313e10c9e4fe82af13fd0c8e176831f13d50bb617e82ed13b50bf618e82fd13950c76190831d13790c8619083231ab2355c4cb432380162692190c2e313650c7e176831713b10bb617e82ed13910bf618e82fd13750c7618e831f1aae35544ca431f8016268a18ec2e313610c5e17682f9138d0bb617e82ed13710bf617e83171aaa354c4c943178016268217ec2e3135d0be617689b705f20bf46a88d4f131d0bf6005899c85f30b8c4d542ed85da0be46a98d5113210be6005899e85db26b4171c8b71351002e459899a801300244a9800a85bf00244a8800a85b700244a7800a85a300244a6800a857b00244a1800a800f0024496800a800b00144718006857700144708006856b001446f80068007001446e80068003000446d80028567000446c8002855f000446b8002852b000446a8002852722e445a88ce852322dc45988cc851f22d445c88ca851b22cc45b88c8850f002c458800884f722ac0054257914a002a12ac89d0015094e44d800a84a32104005424f907e002a126c83d0015092e3d8800a84931a6400342438d2e001a120c695000d08fe349800684731a4400342378d1e001a118c68d000d08be3458006845b1a24003422b8cbe000a111c65d0005088632d8002843f1964001421d8cae000a10dc65500150866329800a842f163c00342158b1a001a104c58b000d08162c480068407161c00341e78b0a001a0edc583000d07662c0800683af15fc00341cb8afa001a0e4c54f000506ce2a58002835f152400141ad89e2001a0d5c4ef000d06a62768006834f13ac00341a589d2001a0cbc4e7000d064e2728006831f138c003418d89c2001a0c4c4df000d060e25b800282fb12d4001417b8966000a0b1c4b1000505462578002829b12ac00341498952001a09ec4a7000d04ee25280068273128c00341378942001a09ac49f000d04ce24e80068263126c003412f8932001a096c473000504ae2388002825311bc001412788da000a092c46b0005048e23480028243119c001411f88ca000a08ec4630005046e003846100090466003845f0009045e003845d00090456003845b0009044e00384590009044600384570009043e0018455000104360018453000103f60018451000103ee001844f000103ce001844d000103c6001844b000103be222800881db10fc00440eb88720022072c33f0011038e19e80088173094400240ab849a001204cc24b00090206124800480ff088c000407d8442000203dc21f000101e610c800880ef04840024075823e0012039c11b000901c608c800480cf045c0024065822a0012030c1130009017603f800480b701f4002404f80f60012026c0770009012e03a8004809301cc0024047809e0002022c04d0009010e0258004808301240024035808e0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x19de33b8a1e8d6322f4036821103611abe46186730f2e1cf2356c8c306361a663398744834303fc03b81a08d2f30541568c168c572d2c3158b4c8d2b318c3b08c648c632d2c3188b4c8d27121c35f4691806a0a42347c5d702b20a4c00282908d1b2e241078b868cb32d645ad8b4b169a2cfc4958b368c6f30543798c168c2b1dac46945218c2a22f2281c30311f60c2a1f2c3e5106e230222bc45f0cb20a4a1d8c309126a0c0a1d6c3b9126e0eca1cac8c104b60cbc31b433f8eba1d64469433b88ae231a18fc8bf03de079218ec47d0d71083e10788be85fb22fc0fb858883bf22fc0fb81df02ef05e40bb828c85f3148446342ed8af216f214ec1030339047614e88c0820b0a5423a41038206041445d40d7917a15c4312861881a31c5c389828e817b034447980d68177305415c8c1680170be434682ed05fa0c9c554831d075a0e54005811d063e0cec5448a77151628e419f80bb147629e42818a0c8177284c51380bd147229dc05d8a1a817b28d45118a331492296c05e8a6e872b0e5452183b1023e295a1d6c3b1023e0eb452d8a7100162a2a346cac715a50be65738ae50d1a2b5417c8ad68d1b0c9c5528427086a0fae5638ad0864f0fac34683a914e20c9c1d68a5c8d1b2a1c1d48a6b14c62a1453c890714ed0ea61938a5914ae0cfc198c317147d0c9e18b839514890c5e1d4868d0d1e0c9c198868b062d1a3e1918a108d1b19dc510468b93be00fc4f04007972a001c5cb4689979e00145e8468797ba1a1c5ee827317bd1a1e46086a317bd0ce664c8339192d17562ea88c519ee208c67a45d599ea0f2c67b440b8baa34842058d1e8bab175446346859a7a0b7c69f43af9a8a00246a343ad872a29241d78677063e28921cac3ad0d0a0c8c1ca46858cee288a0d8c1b1117907565a581d5169919de50d806f143914f653b8a790a8614f4149466988f21442332c6a70f1e11ec35c4663856a0a4232fc23d04da089232ec8c70e2a183a32dc47f0b6d196633686c08caf189c312845e8cab131c300439d99b60e7466e414d829a0a4a329c8c30c9e26143a14651918a1f844bc87e28c9f1cec461464998c631943b888c28c87231c432898510d90dbe15f836e8817102c206c40d11890fee1fd88c68c6f23041558291006e11ca04cc2e101320b9a2d8c5b11175103643f840d118d187e04f832f060d183e43d87b510dd183604f8306879b0f041e688d083bb22fc0b8820703b9057e0af80508c1723141e4834b06ed023e045808f051918261b0835f051917fe37f8709052517f646186730f161c5443d85f88bf7230c3a089790e8517e639e88c28a7f1f744624065836206dc032845b83860a421b1c8c708b60fdc1708363048e20d43f9453b8a7e15044694539900e200c4008805052614e429d88d28bef336c4048cdc8beb1db43b98292833b067447681a08be70ee449c83b4892f1e743d388d2807f00fc24b88c0888b11141da45e7888a0eca2eec6a5051d176e693842f1a51175668f8d211106230a151c3db0545173e31b88d2899f06a42678189031a143a14dc29b118115163d585448b732c0458b45af9696071c5a642a3848a0a8a2c3c5770b0d165e33387428b1f0d541ed83b28b1b1d1446141af907216120b1c163035e0a3a24fc349093d129634188350949162e45e864b09b217bc27444bd897a126a0d4c1a9034a143a2c4c1df117d0e8e1d188d08b0f223423082038fee25ec3fd41cb917a22ec0e582030c39151632885448b0b0ecc4a283b68a3f0f6c28f45839a120b446854581924a077a2bfccdb19ba204c40a82928afb0a4c33687448ad3192c32780d0896322f42bc84b08acf30e462542bd99460af4652454b9a56152a2b2c6731189158e16083028a9f0d541fb454d8c3e22f2276c4ed1a69152e2768d328a93200c40088d28a8f164c2ba846a8a8b228c45745299112221c469452187fe248c1fb423f847e090c35b41e1917e0784490849c8a3f0d0c1d941e7917616c40f385ae8a3b1fd44c687f88953069c25442038412080c2d644a989520a4a0e5c1cb117513a627488bc89eb13d425d44a98952090435b44a9834e12a228dc5cb0b8913de2e585cf11a50e6666d839919b913ce41d83b289e31b1c36886ba89df1ae44bf86b689db34bc16d8d3083af15e43f941cb8396075c2d644eb88c22192274c88d0af21852273c6ef103a1aea272c5ef0bda0a3a271c93d0609138627d851089bf060c14744d5917e05d424e44cf917a187c4b98616897322fc322816903bd12de4108829118a0d241da44b58b7a25bc2df44b38dda1bbc46944b1917a223441a86150bde17b4230828f0cfe1fca257c79b0f1e0c1a0d5c1ab052512ae45d85af12de16b224fc8c702c2127a254c2390525129e1248292894b230436f897f0db9128e339887b0fb912860f088be88b31164461449f88120ff224ec1dd117d126e39685ef09f612ea24cc5a10b520dca239c8c1053e24cc14d429f853e2302082c1050ac62312238c349069e0e34463425f8cce1ae212cc25f04b20a3222ac26908a911be44088c288db22f4447861488d70acc2f485550aa111a6440886688cf15d42de44658dc225ec3724463918e21b44c3886888c31f0c3e2828e88bf1bc4375829288bb222c463445b86aa115e21083f6884b109444b88bc859b1d6c22b42cb8596)) (q (ReplayFast.packedGroup 6 0x5943d1402f9176054c01781428f7719ac33046c986961b223d9c09f02bf0cb4186406b80d6015c0af47b1917607ec07b81408f5f1ed422283c711891eae01586e48f4f1e5c46147a384ee09e4146479f8f16230a316c7bd0f7e0a3a259c4b30c5a117a3cec7bd045719f4381421f843e08ac3f9479998e6315c61d8c428f27230c3c585f88f23074c0cc472d987e3162395cc3f18a51ca660d8c30800f001c602471f97de3012343cbef181510de21b86868e332d445b3470996a22db233bc67716751c1e5928b3a8e0b2c945a045d58baa2c5a356cadb15e50f761ee8aec8d1b2b6c576468988321cb4635441988321cac62a441988321ca4620441987261c7c619439386ce1a3460e4367800e1a24603400786ce0e4c20c800717710d9e1b38bf087271a3c1c9871916fd1a3e345870916d11a2e342870716a51a1633b8705167919de33b86ad164d19de2ea868b163117562148685160510a61ee842915dd0f761f683dd15b9009e007800d052a00ec12c80268b0f174c0ab868e8b0703f40798586897b0abc26884bc884f226440c4317862e109a19ec31714ce0cf433b8a7e87db0c5c1f685d514d1102e2c1840a8e5f160c397443d887a1cba3c2ccd719d11df666c8ce68ef3335c67347719972332a3b7ccb919911dae64384388ed3318463b476798be31da3b0cc6118e91d7662f8c748eb330e462647559822309a3a9cc13184d1d1e6098c288e8b10cc5fd435d96e60d723a1cb7506b91d065a48b5c8e7f2d1c5ae473d96922d7a39dcb1f1661002e0058b0e886b002c586442794ce0fb218bc427062e2902213ca3d14a90ebe69b83ae87d734dc69d408981122bda1c8c08915e9002e044800b15f10c9e1c88ade81131cec1f58435084e02241938aa68e770e44571473187222b821d7cd39075d13b669684ec88173474205472f9a36102a35acd170d69160e6798582887b33c42c1443b99de10f221ccc9508750ce66498438857b324415e833919390af615e8ca88e5b3144395cc3d0e5330bc38fcc190d1b300c344c36717d910ce5df843288632ef4218441b9776106a343cbb708310d9e00386870d122ed41b38bc48d131a245e946878d0e2f821aecb8506b90f9e5c183e6873f2e041cf443796fa0e4a003c719086e001c5bd868d1715001e0038b988e332d94384cb4f0e0f2ce4382cb230d5b2c54345caff0d0b2bac214c3dd15b10fb653e833c87bb19dc342842907da2a7c53d83dc8d0b2b1c565467794ca175651e8a5086472744191443f939e0c8a1d7c43f075e1a146a143af875e352a21fc43f0baa1a146a045d5875e35222c1c5831a0e175467e45838b06344221ec43d1a0a175467d443d8b06343a21dc43b0672328221dc2bd195910e621c8339193d10e615e8caa886710cc21c8367179910e63448bda88671a1c5f44431886210cc1b38bca88671a245ec44318d0e2f9a20dc41b08620d9c5e444318d122f5a20dc68717c9106620c841b06ce2f1a20dc68917a910663438be286bb0d7420c868d172510660038ba087cf10f41f3868d17210f9e0038b9e873f10ec1cf868d171d0e7e0038b9c872710e41c9868d17190e4e0038b9a87230e4421980891546106a1c8cac7159d0cf619e843108320f9c550433d958e2b32191c39f0cee0c8c1c9833d07221a2a1a7c34f0f762312334ccff07ca34020fac1f103de07d433488ba80cb019445e4449918e107c224461598c6319432486148cc30004354867f0cc112fe461887b0d5912ee15784bf0975197e162832d0761196e000865e8c1f22ec2e6865a82bf0abc0af453b8c1e231a29cc801100614ec29c454580121512252c4a5118113d615784f488e30d0c238449b855e126a1b4c36911750d0610383408a330bac47982e4828b144c4ae8518828722ec0a189090289151e3e2854687fb0ff446343f787ee231a1ffc3ff118d187630e88bc8c33186445e461b8c3622f230bc617117916de2db88ba8e07000433042d185a2211236ec7df11890b6e16d889e8d37001434d44418dba230216fc2df08811be63a188c28deb1cfc461422580020892373c741118512b600184ac88cb119446046e18dce230236fc6df11810dde37088c085670ddc46240f5856603d22c8c2bb0b21014615780508dcb0a54013437f86fe23121bac37511890dee1bd88c486f30de4462437d86fa2312371c1431175051e0a388ba8aa30acc2a841b5836a22f20dbc1b7117906e60dc88bc85330a6446046db8fc623122d9c5b3117516b62d688ba8b6b16d445d46d98fca2312150c2a111810a5e14b88c08daf21a446346b390ca231a244c7db1189111e43788c687f321ac46343e990ce231a1d4c3f9118d078e0f188be83cb079445f4331855e12ea171c009088d00ce0198489117502261f480891502047c53b8a79150614dc5318a6714a60cc451c80a11475022635983a914c60b8c35980890662295451e839f0cee0c8c1c9833d0d160e444e788e713a10b8e5278a5305c60cc2044ca39011228ea368c15b0d9f081c0f44141828222ea366c26d04ea0a3204bc09d012e0a3218dc31b0f160c1a2e8cafb0ba22bf2251c4a311891b261a6828c8d8f00242234475852a1a84249847486db17241b646c58ed21dbc469468b8d16278a1d4c3a914d5102e2058d248d6b102c69146b3875229b2191c323141d) (q (ReplayFast.packedGroup 6 0x264e26482929323091c28c498f898619ac14742e585ce24c4172496792ce23124b5c247048a1fde3fe896b0fed261603682e693070f241594981918a21ec3da896692ff0a6c14f83e5048e1fca4b3c6dd12ce1b624bdc77302a625e600182f1052125d601b80d48b2f230c3c5859692e3000c14948f1918619ac43d858c894b1a0438141b98f4212920dac8bd037223c40da419b83f6066a1c6c8350719137e107861c84471ed44458870825704ac11184de92cb230431b8c1e84831b0440882410525247e06d806301a523f645f809311cd067e4638175089905663ca88c282af2bec57e815702b20a42033c14100ce1b8a038c19b00e2067a027c0df01c22342026c04f009a066247cc8bb020200b40a044eb918e2234275489985760a4a420c8c3110223f237ac8c311f21bd2334c66910811dae44c876a857b226415e4731887e1cc221bc897086d106e44b841a8863225c2184745912e1d121c8c43f07210c9e21f8326811310fc0444367887e225c1918366800f0c8c21f8897000d19de21f83230ced1a1621f83230d0910661918897087e10621c9c323087e225c1c98c3087bb0c8c21f83dc8d1f10fc191868e8d170c8c21f868b16cd175621f83230ba910a621f832308510fb621f832307d9047e21f8323023d1cee005873a887b19a421e440b8cd2102a397c6690e5d10ee334843a8ee3247c3b8476f923e1dba19cc899067110e644c8c890871258e48f8cb492c3247c65b46758cea230a4afc10b01e9010e0a08043028d257645f83c704ca16241da80a3014a1b224adc8c3051e253433385f892b316bc5ac49439176183c23f85cd1285255e14981530cf21fe24a9c8bb03ee05024a8c67f04e1253e37a89750dcd253638d871d051d252e44688db90f6236a2dbc8bb0b6e250e4b385b091f71e3447d42679696074c5a6426184c2099c1464941917a22342bc861c8a6f29e429b8a768db71ed40a986da8fcf18b4147866b0fcd24de3388292926b22fc103808503c524ce1e7892d876a25241db42a9854e0aa446849298f421e220e1c0590386068a493c69718122fac5f94925983e308434b8beb0e3d248e30b89710a41246634e86a1051d138e1328315086b138c183400b887e10d44928ae91246246400549258722002a491c15515a9247e657834f196110fe54d810315390c8e1918487087d225e44b88c292330c9c04444ff89fe13641984917810a241248ac3db0779140628084910fa9244e2e88ad6922322ec01483c902020502487c8c309961dcc327490b864a0c32484c50109220412118c2310ff5241e27f8501051d241601d80290dc9240e299853511a523f6461867511f713342fc48f992ba163227ac4d909e923d634187fe91e722fc477c20b03c1208e41186b891db22ec410856109551ae61e588c4846f1aec11b86b88277052409d850e83b307642df405380be014a118c2310fe5100e20a84030801239e45f81f7094123961e483b491c709bc470c3290a05237e03a829091bb17242b683729107117c441466f88be0a4c33786c08fc71f8c45e48db8f6a1b5a3f1c88d0fc521fe43f86c091b30ac414848d7917617242ad836912ae16da46ac3bf11a1233e2e48292867b338c6728399199a334218bcb4b0c6a2d3208fc317023e0cf2466cbf31811176657d85d915f9232e2ad88c98c820e3a0aacafb02aa2bf217acc6305ea319245cc56f0ff608542e248b79982334245ac06d019918a617685790c5122ce57d85d715f922c65908b28915f10242004639969618e45a645f598c617d463248ad8326062437348ab835a069437348a982020df2453c61b03b21482452c58d034e17e2138c6670e0505ce138826b051905c60b881730519227e10084a0913b05940b3828c905320a445d83c9118a19cc41188109053120c41486bc8a3b076410b851c91372bec2e98afc9133322c3d38c8c912f2ec433a8bb2912306b430d48878ce61f9a2a9c5530aa118a609985c48c47188c31448838526115c336887f92ae1afa279c5c90b7e13ca437c55f100e12223f1c8bd0c4a1f8a436c551051d21ae10580cc8c5318a4469486998b631c2029c05300a1219e45f820b093921961ed83ba89ab081c26a484792ca16c2422ccc51087334c6714841887a10ec27686b507d6152c1d7483f8ac216b241ec627052520ee2c98595051d20e65948b3e8d7b1aec4ba86bc906f1254252447788ee0412418c8bd0ada189430e4819842e076c30e48118d7204ec360457d9186116416684cb0af9203e1e485f2901b230c33988850bf1202e24288210d7120263ca84851007133432085108fdf0f541df83ba882722f42bc84dd11261482206c41308191fae0a4813b0a251f0646281530f81024646188850d5d0236046809105191fa61f283b68fcb06d448781b68fc715c430e47e187ca0eda319c3e507b61102259c8c708460be20b7c45f0c6612ca0b6c16f02da1e8a3efc4d30a5e14b23eec83505d91f6e23d81048fb314e40a9847f02891f5e196808706191f5623e810480d70b0c046806a8f9f230c26288850f25057e04b815e8f97231444286730db91e4e46186730f251f1e264852f0a291b86149845f0cf21b823e0c8c50db21b6c337855f05251ee63db87b9051d15362a6896d0c35198633386608f771edc3dd4153900a201c149414382ce) (ReplayFast.packedGroup 6 0x7a610381f7010a07a2525c823076d28ee4608335007a28ea390c28f0e421c0a167c2cf060528ee46083e304ba0a5a1f6c3ed147328e40508a3a91d701b44754a4992a23032454c8c5079222a2523c087061122be1a482c1115d251e4a383fa8a6f0d243a043ed87da047c29b8a62948b0d244074a4391861e2c2c645018d4e1402520c4dd0ead28fe1e383490775263e46186f5131e17ea51ec20f03c128de0fe89c492fb1fe44be87fa946b0c441834413917a192c2094a33917e07bc45f81690b110c4e1878312805322ec014814091330bc43b6889891f700fc06a449b80de01b424d88bc912f124c3edc4fd0fb51a261cf8b5516d510fe45f816913890c8e47d88c2857b258415e843f112e0c8c3448c80873f25841cf443792c210da1f3c96107cd1d0e4b0874286bb25841ae436792c20d9a003c961000d0e4e4b0839290e721cc48149b389f226ca518c4f90f1e1e2244cc899052108d611a8224945f22fc0b481f1138926ae03689aa945b085c149423790460f2411b8485117528ae3ca84850a2128a646388810e1e1b5a513c26f07c61612234c8c70e2a11a2435c03d10d522c634a8c4e8e6b2d6432c862b116115de21185771179137e250858109bd1cce22f845709061af20d3c1a70e6a1ccc12049c18812107c16081690801109624789c08843109421087f4944b208c1e386508bbf0f3c1da450795f6177c57e45058a0e14142db4a238d56124c22047378e6e1cd429f49898fe626243fa497199b6337440a89709443305460b80bb11b1287e2e385c5007e0f9414b4a1d841e11b250dc48f0b9a17024c9c99311852866039837e9327264c22c49f1892227c24fac8c30eb627d2475c207036121b607980fd0b26155c2b9886c823b230415088eb0239285e2f485eb051d285660a85ff182d284e2ad86250f8f17242c8452f8a5e25543e3496196f207f45bb408992c2022448e8af081130224584491d95f62bf448e8ae8942330b41628c2a92e3336c4b88cdc90db18b44364a0f918a158433984898912262429f4a0d813e22fa505c8071186054c2648458941307bc04f86d0940f04f414941c987ca0eca0bec17d03920a3a4afc15d06b2257a3cfc79f0d8128161f283db0ff5280e186831906222342500c8c70f6a1dba23bc6a708ed21961aa8864893f127c46349ff918200f419782968663130c1984035865a00d24fec8bf012607dc2c0c8bf0b02128226ac4d5117d27ee45f81ef113a16224fcc9b713ef31b46378695189e1caa2dac8bf03e2023c2c4422f917617242ae85b4843b087446188f110f608bc4c985f893eb19c437a4313862623424f9c8bf03e2024c2c445498c7e15224f8c64b05d927be04984e28a5f13242978516926f231443d81530db626042ae893692571c5449549ed917e027c47949cb9696073c5a649c5917e162447f81e4925721ec3b74741918e102449f473d8e821cf45a58b4d16862cdc4958b3492e718241fb4771918a21f429f45138f161c543c441978a26065c288476f918e0fa44b984468d230dbc19680990d211dae3b58770887310e43b8441b88721dba1cfc39f08350e461c88b0892c30224585477192c21dc24bfc961198d10ce15e8c69190110c6218889708662ff24b1c43117f125462188bf6857b0af44b14339990a0ce2322c0a3139507f60fe86451175165e461878b0cce1a94120859688e711cc4bf47e790f61f9a370c6e11181252e08989c4920b22fc0f8889d03c51b6e36d88c48a03165428048db8106241234ec69d12a11eae46d88c68f3b252c46347278e4e1e72330c7130cc109a613487aa8897112c462447588fa11d24b8c3a712e1253e4a788c28f771c4c3dd46ad8e621ab24f5c4c309b6126a0ddc1bb1179248e1078207124622f24f4c2071179279e4458446819f035447f80ce93cb22041fc49e386ae0d6414649e187aa0f7c4e649df918e18241d449dd89ca252a4edc3cd076d276643d88c693af231c387888b11b52756445846293a711544e8c3c70769273e6418338938b271446249cd83e607ac46849cb814a0a324e4c8810dad271e38788c6938b054c2af86dc938708c414949c18b9a170a0ddc207037526fe01d80d486a704f409885c686a30d441a9828c937b0cbc18649bb81460142474c09501360a32405c6731015175606988e901a910a63b5876e82ab10a42ea85b902aa2ba24dccc6d136f258c63f82bc8fcb1f9445e49b58a2a255428b48cf8b9a233a073ca7901ce29da15bcc15056e305a49dc63711811bce60a893b182d0ade37982b71181177635385dc927f231c1d4893f07f926ce3d4878d0f11186630d89690c3126ae10380d28d4713ec26085e3135509ce13986a3118126c645e8b350c562cfc5aa49af81461e8a422c43b12c2211247dc88111f5116e47d88c28383070422d49ad918a157429f47258b9215b42e2446d917a136c2f7846c8e431c84392828e93571c9426d833080570034134802b134523561e288d48cb32d6c32c8b35167d26a63da893182a61fea14dc8c1023a24c414d49a7911614ea4d2c09b0dc9268e146808f0dc92686249899f8b2a041623c8104933b0c5c31c829288eb165423a499b8f1e121428943a3812a26621ceccdb19ba0e741d146e3917607dc371499980d201424b8c3a50522204c4b8499792c233124cac06d05c9)))) (q (q (ReplayFast.packedGroup 6 0x1c7a52dcb210d0a294c52d843694bf045c08889928b0f161c57d4a1f95f6174c57e486d8652158a3acc8bf02d227ca3a1c10f0bda21b2015c011001e00aa218c74308610d761ae84308e8b1d0c3a244ed86ba1d121f5c4ed07d5017e02f87589377017c624489580be311a1c8c39114bd02260448a5e87cf2dc41f3442f960e26ea1b9c895085e22f2110c373143d0876110821c92e725cc4634a7d94fa230a45cc8b9118d29ee3db8a7a946f2a9c45d49c19552230a115c70d045507a605084d482eb05d40f448978d4e225a3bfc1610efd0d161a289c08acb0f3c41183c90aca13ba11bc3c7046d288e51188c09297045c4a5492b9256231a27fc71709fd1b7e36f88c2925305ac51b47db8d4e1f6a2eac5d5118505f6094817c8e13124c176468b8f1624a21bfcc4306fd08ce119822486ff34541bf44378d1610da1d8c3b119b51bde37b8adc8e0b2d54384437f98ba31c44e7843906fe1c1256ec2cd02a62b741494ae789f613f41474ae5917e07bc0b481e495c7056c5264ae182f6248a382cccd118a32ec2fb85da8b7316e43824adf84b6187a3a7c74b0e9e262256ec67b0ce21a6a530cc2114c12b6e1608abe81d329e40748a76805b026c016413d8cda1bac35f4131827a04c42df471985762882331c719086d0e9666d8cdd0afe0e9c1d2866295b314f40034ad38236045408c8956948f0cb45234ad192fe334a551c32904b62a8a38ccac10e31145628a851092cb22fc04782fc8de729843798964959f22fc04982fc959b3024358415d865a0572179cc6318ca0bbe17782f311a10f4645d803107a11d063a088c694db231c20f8a6c95970aec1484ac996de0f9a563cb05137523ee44e80f48b0f161c57e44ff898a13fa358cc1f14c1134603788fa8977134425d405d8d1a16e2025c04b00ba0b9227fc5e309fd057603482e0821322f40ae81090d610ec65578cdc812f0cb404b83b0958b025c4cc4ac38b722caa560c5b90e0d22666318c6505ea226255fc32d013e0ec255ecbf5181122663b98898957713243b985fa9573315c55bcc1f14c2310a158cc150562305a492c92514c129f643d8a7c956b18a44214ab382a61fe2002ca73000a267247cc8bb03de23e21cfcb6b073d2ac62dc8b2b167d11a64638a1708d1270e11e82249173105420283fa8d1f1a3c21b48439172270a2edc779132e210c2ed4aaf874a0e9c14848ef917e027c4774aad848e0b82555c4810d752aa6339887b11492a9e2e4855d0b650926124858c8bab311462b8c3b13ed09a603185d4807300e404182688d6b1ad41464aa5898a110a551c2c1062a024c1864729810a07c43684477891611da003c00706ce1ca4550c69717d52a7e18c82de953b1c7c3944a358cce12922f0c5e10bc60a3a192c325146901e624e80790b112a6e4b485c0951f19ec5474a99917e05ac2f289e909392a5e09e850e94ff0c1449e8a7e952b081c04f849c91d723ac45e4a93831a0d02548c2c1062a1f5a2a8c5730aa10dee1bd88c4951f204c3fa4a8d813e0e4a433c8bf013e219a226c2c108992a2e339864e9513027c26a4a879176173423f85b094df25b4537415595d2055228ac1370a292a160b5858903de22fa032c09900c90c163cd878d06092a0e3c6851082ab0f740aa4a81859a13242fd4a7f8f361e34183422b8cd608aa36fc4cd0dbd244e052889c85e3318c1788c6482ab16e44898154924b30044608bf518122492537c115023229ba4bccc6318ca0bd44bc85f489eb130c27a4a7d8ce617e253dc66b0cfe1c0a53ac9f51325174e2e985d705251c9e335872694e72d2c52a8b4c94e3122c1474a6f82a61ff410186790ae20a4a07ac0f701e929b616082f884130ad414941d984120762455c44311560a4a535c0070e5129a6098850e94cf13f423d851094cb19ac22d489f90260a4a37bc6f7052507b645f81ed113d28e609c85be8d6b0b2432d454b8d6a152a508c3df05512586206887b0565256616088e28cd30cb4306415592b228e40aa42bd9422256451c82bc8bb7176c334472994221ca23acca110eb1159e5088566800f28e44ac80068cef28e44ac86768d0b28e44ac8684883328444ac8a3912c210621eeca3907b91a3e51c89590d1d1a2e51c89590d15047e51c811e8b7325642dc473b92b21cea005c95900162c7c59944ed8bb613b22a5c5db0a9529865088c3494bf256458e49bb92b22c6a02fca11186d015602f805513751b7e3ca880c827704ec36f49018d061ff2185c30512020c2a52ec32f013e0c0a4bec56f100e25f241ec625107900b6016802681f303e407a409d805a02740134393865a158a1b3c959142228e41b3872914b20e4a52dc5af16691dc62ac87708e131c241cf43d187a20502521c67314852796463871513c929665ff86f31801176e2ed8d27112a34a22edc5db117919665a2865894af117c2ff88c107b609bc1228329054129560e981cf05211d060b4874092b32c440b58b12928f22f459b8b4312b105ae0b588be921b0d3c2f9437f918e0b04211837e8dff305437f8c1686ff231c4a383f686f70dfc486837a8eff108c45747758efe1dd42c6499b932e334a354c6a90d560a3a481c9030c7e266a529c719086d268627e86ab1341294636483b491ef2314402896685d70ba447b82ea848708b412187f6949b22fc103809f0939) (q (ReplayFast.packedGroup 6 0x230a30cc6191179016e163805a8d3b1c6c34e47b193ce231a00ec01d0032055a018c0310f61051e13c8277117e0c045ba404386fa010c0a340418542010414b403580da00d25c0c153052619ec3fb47c1918a1ed443e87c096ff19d446185f902d20ea24fbc9f7118d2df61e383ba93ef139427548778aba1642439c3c714a10fa61f488c68b3b1ed44f3433993ee0ce22cdc87710e50cce2ae833282ab166c2ce851080bb055402e47d98c7e1f625bdc3e9118d2de61a589d291bf07f40f146db8aba1b6a021c04311bd27fe460826f13fd05c60b886ce93ff0f8c4ff4b7784de29725bac20702e21272555c2930bfe2aaa37bc6f711811b661e383490769129e4d684a70db10b8600b80110592108c17048258222044c2ff46b9904a1ae25b9c823076925961af836107ea259202ecae911762b542e8805c947f0f9451f43178cee0c5c5294b718a02151c14741b5918e1794446846280c322f40e08291033a01840da4b6f906a26225a2cc6f136d2c3e34188c0835714540d548db8d9a236a191c8c30e2a0c8a4a3c0db161d014603480508c172314080860a8cb71a7c28946238d3e1cca1a3c6230df60d1a02dc35f0cb5012602d804905cd1cd65948947168a1cd20d8c57b0af206c2569c83515a5241e14789070fa92db6050830296d701640e6c40f03992da60c48193129d2d9e3cb8b0c87870f0c1db4703865a0dbc281422b87ae0eda0aec22b0e06091c1b7815c84d3036c1344437966e10da5b2c34f06921b5a0cdc057033518be317816e96332fac58c493989922d6a14cc8c1053224e414f47cf91861c5c3e74b5f91860144190878d0bf5055e0ab85d111752d764468373117a01b404c4911917607ec4884621911a134c3104935917e07c40ad8934872b006400d801d0729283e24185b68dfb283c46246238c461bf41a34b5b8f2a12142874a9f81fe0e5c1bc436b866a0daa345c69f0d1523662618a2a83ff0f140ff8a9e833704040cd42b98572236250cca190565073e07f81cf03311b9604186e48f2301643c84b55918a19c447b4143857e050a3f2c1610fc92d4e0e38590882f130c4da41c5917a058420b81c5036d112e225829296570d8459548db91b60a32572c5570bb91ede462855d100e1942158c6230c0102ee3588ae5056202ec5398a52894b1edc2524b518b9a16ca2bec8810af9202e3ca880a969f208c1dd4b49848e1a0c4ff4a0f910a23144108a0e968f0bbc37c4b418f2a12142774b3d918a20842ab87bf0945269e463870f134d0c76353831c848301cc0cc41cd839a06620e8c5dd048107360e881cd05212cee675843a96731f6429c84c91369295652a819c842f076c10b861682c714fc0b185f8883b10744684b33910a1562598c8c501fe067403b837c8ad715ac2a94b2b87c60eca593c3290619238638a82c511c11a763e1869c87d30fe44c683e892db2d541f347f98ffa25b43fc4b1d87da2c722a6c54d1179160e2c1894c964b22fc0fb8acf012605ac26f483784f220da012c02511dd2c8e611805e963f294c3158a5a8cef296c33b862b14a52c763568ac6962b22ec0f78b148d8719cc3614b178f6a2c5a58dc349101d009601288ff117509ae45e85790c520136290804d0c39050e13589c2804b0094463814311752c664608bff0c6e2a7258bc8bd111a15e427489410c5201360c7804c828722fc0f78142962b04040a34143917e027c4e2814307112c4e31c82670b0d2a461328a909623288415a8a149617015c584499391760f2408089528bbf11542ef40f581ea264a4ccc36f133125264608c010d2e2b321bac20f03c103d633686f4809b1fec11888190525009645e88bb117e2c2c01283c9118a1e7404f8a84804b22ec45f8025013e2a12012c0f5117622fc58583e5162223142b281ef020205040218147013e231408088bf03de22f4463888d0af207844fd84df041e09e401284e9088a01bc0c787fb04621b5c2e98217081a22042df829306ea12342478aaf118201344a44b11917a22ec45f879d013e2a124a4c33501a916d645d88bf03ee24444fd456584ee0d2c1da447b913a16d207ac3db118222ec58588c701ea1e5441183c90aca231423d848110f619cc53e89c1098618b40a986d881eb252407a83b4935f22fc0f7889d138903d613c8277117622fc4a4889d13f626bc1c580f4953f104454f4b0f80c6035241bc277106d175e2eb85be930b0b044c24837917e05dc567464586c20d7c32247ad91821eb441b4645917e19145194985865a2612586c8a504821632585c8ff11752c2613b8ac50f452c1e6368338937b175419c4317862e14f2043c08713792c164b18c0c95ff31bc19c47198e32285235ac6090d69081641183cf07921b6429f820504812b9660088c117ea2a9c6048beb0d2e1ac24c2c4231309156614787b90ab214fa47fc8bf146623fc5724aed881a21ec49f44a58cd61292259c1ef15fd0be617c84b306e622f42bc89888753103443d83a8920315e411843eb911624021d7c3eb075d2b4e2bc8aec94df29bc5694b038ade1fd2580c21100da0cb40324aff91d21b3a57cc4c30bf126c64d8839e95ef096c4de4af5823e1a32579cc2311290cee1608af285970b2c19d4af3883e0fda577cbeb154d2bb6449868313112bae01f85be955331746384aa78d0e1ac453086371802) (ReplayFast.packedGroup 6 0x22ba091c123090a0c441a2877f115e0db42bb84ce82470d2446a88d107720f941e9877f04d5029e45f894d08e2230414a87150aea029c0948123065a0f5c0bb8867093a1b0c10787dd11790676342819c8aeb22ec2388475118111c638a8a0d065502ce3ca80b283b70d0c0ed847088cf0f3c1db436d906a0db20edc1db07d510de0978a6886db119c2ba85c50266210a0d2c83514360db4149419d963e10da0c4c077033902e60c481a50c35010e02180b905651f7e4428a8a8f8322fc04288f28f53231443e87b50f820a4c4bb894a8e3f0d3c1d646f392921bcc3584555814212722a7c28f0aaa153a185c8c70bca0c2c3ce46398af22dba200c3550801141e3588a6114b21c7a043c315010d007631c826712e1001600e8507000913d62f784f48f27224c52046e19182117c2328835091e1b823c4c01500262b123bac6c9101d1dc623088c68ebf231441087b6884b286c4b48424825b09944994127825a049c2294757865a034a235c57308d51d4e41183c7079e231445d8641107d18d631a81c71179187e137861e8e8f300446085cf0eaa2a844a8472990020cfa1e1c3d507851c1e19682bf06050ef601283bc8dbf192c3ef466582ee0bf228cc2e90a3201bc1b985208c172ba42e8841689031cd456443d98e522cd20a6c3d307b2234209ac1110902053435b81350b7d156646288c30dbe2bb433987130cca1562224cad50c15017602e870686b7005c00888c706b61122377c7711189174e08d81170ba51bb645d84790b6d1a364608683106a288a2e7c7470ea6296460642e1866a01b411e82e0850f0fb4346416f8dde1bb414385cf02dd1d063d185028e43039c0748acb0a79105e5788ac684c71e3427d8416844b098c11246f1869e0d543fb46eb87ca0eca374c2c50e462dda36dc3210bf91b1e04f8a848913122446246c3951222fa2c6c8c30e1616322a8c25d0aa11aae2e684ac8d1f2d0c5ac467d81d2001232fc56d142518ce4608bff0c6e2b322acc8c50f9e1562317c34f0769082628382088c172c842d7868e8bcf054c3ff45d9917a108c475451782a61fe20cfc517118d0576463819f07ee22f42bc815c889b113446345c38d4e24222c1c4c30bb90b2e16588c68ae30f9415043d1917604041e8425f8f2a097a2a8c3c7122908ce1138232846b089c11a42b985720a622a7c83b0aa114fe46282290c150d461a8828d059208a44e14031806222ea11dc0210046230412e82ab04760f6c08e4517883e153a11fc61d031e148210ac293119e04d42e1414d842a1adc11f814c894f027c1c4430b858a1c5425388210ce61c54185879b058a238c18a88c109de11f42a3894c894f202432084cd0142197c253430b8c821c54162830b099a291c253c32d094d135e44e89f286171c5416282650615129e4058a2b04e62db2250c8bb090a23b224fc5cd0916170a220c8151605107626b875f0ead0b7e36683b284131764104815683f307e416f43f5851e19f439043f38f521a7c51843ef841e12821ebc277057e2db21d5c8230be50e1e45e889304d50e0e3a1828e861b0c341c94359861a231a19bc3370d8d0d5e1eb83e111a10cae137886c861b0d5413b827902ee0cea07cc28d0d9203e2173c2c50f3a230a138c91904e10b8e36d8292838705ac0e1429d841e082c3ee4223917e021417e8595117504961a787b5101e2312090c897106a0a743c388bf0f421aac341888b052a0494220826f02420c342c283b30bce231440387fd0ffe0e0c1ab83870ae222744754121906a049439187a10d56088c14e87870d061ba437586f10242222c14982e30eae135c0c68189117a145c4fe82e6861b1a0c220888b0c6611d42b788bb071a26241a7880f11890b9e23a88ba85c71d7c461429d8e461e8411186ab09fa1e22111c78b1185070e1fa86b2835b1e5424288210d85065e46383490e81058e01283b882bb0dcc20f8988816f0dcc449849f117902ce0a28197140d025e1ac83b2811b231c1aa8a6c80d70cac1714067882a107202ec3ed00b901860ad81f10385014e0d681930c2d01461b78096809716bc31c88bc808f0d841af808d00ce0e4c0238067061a014c1b0835f011a0d24462867310f60fbc1fa83f107e60d3c3c586a50d3e1e0c460832f0eea1e4c452832100a2236c45d86fd1042129c29f816300060a74438822300962234317806080cf014c023836106be02341a488c507ea0fc41a7827304f209bc3d188c1055e05741478b3d05fa22ea029c053052a18241b0835f011a0fd44cc4053852a015c304404786c20d7c04683f5008e0a5430480571331011e1b0835f011a011c3d18388808f1c3c1f983f506c20d7c04680530692253459e871511c62304462867306aa0fc41c483ab065a0c243d3806b117a160c58483210166011c05b865300ce25ec173430d87e60fd41b0835f011a0d241a7830d05fa22ea186c8c50ce621ec41089ad153e0cb418640cd807e125410380cc837306e4460415d8cd605721c8c39115f602241938ad715aa246c57e43cb918a0f2c4154a9f862a2d9a52fcb011179241e2ee890681eb230c3ca80f48ab3156446244b382b612ca05dc0bb1181266600689988c5f222c5ae4287850e18ba1b5c36b1181290e54f88c48d171c2c345486f90de231219dc33b118d28d608c8a5e93cf1c3451a471b9486))) (q (ReplayFast.packedGroup 6 0x27140f088e912be042c0c081bc935b2ffc4d688c0870726841c14acd8e862b3221dc5ef09ca19fc21d4a23917e07bc2c4443b88c2102e41a81d6867b32f44628cc114460cf421d854b08160eba578c579106a125432584b495af013424784b4959b12f414745d7891e175a510c761137210a45104acb9642294c33e819c958f2cd459f88bd0d122c4c3ee488787ea221a4bfc9cf08721df4568843d19c625fc1d74ac58f6a2ace44085e5111a21c2544cbff17d6292442f8a88952b152c1d7421395ea084c5314a8b8de6217a544cbf312d21e645204a7d960e106c51841df86be0d840ef490b8e1610720efc8bf011e077a449ca15153908ae1e0822a883b224c20e426184c2242a484c99b0bee2422422cb0517e625a460484290d621de43cc8844883b1a0c3d0841c8b0318dc2c04a798c6e2c8a53bc72b086524263bc890894db1d845548a4094531cfc395841b15fe28c250dcc5713322ada2edc75d10d210a42ed49099436338c48483ae944333043be8a21067a10f451448459436273c42283ae921310ec4844845908a2422535c54b075d102e2058a698f0a265c1cc8ccc94c326e421d8cc10679291e6608a208eab2ffc46086370ea9290621489cf14631de44cd843d19c628a61d7897f8876152a15ec41918de0af2219cc6d08651df64bf877c944725fc66a4997932e1df2510c99719a91d9e62e8c728e7f316c3b3473d98b631ca39dc73b0e7d1296252873c8017002c39e443d9a2610f2397cd130e5d152e689854a9437345421e49099a2a152a184c79b0eee0c2247dc34f121110ae00788fa80d710ac03547118e22230a44fc89f1185284e54a88be8aa30d0c2a843318e2e0cc2306c60d118924be497897a941f159c3b0485f97d6217a503c62d0ddd270e41183b8936709dc38342138e2a26ca035c21300d5188641e86208c471e2c3114497903a125a104c20914a5217e5f986328f33313c3cc885f18b525a6627876718b630ec099485f8b02217c2ce454394f2150c53b46ff966a22f449286b10dfe19dc08b8968936f26dc66d8cdd18da20541d38978937729e453b80e90a8622624bdcbff11822c144bd476f85820b143b746f397ea302437949ad8c6e29aa31acb4d0c6a2d2a010c0230042225a4ccc111022628524c4c1190236285200cc0190036225a4bdc63715e525de56a819c8bab17544db496981ce1c622edc9cf1a2a176a11cc2390f251c462628711129d258e463888b145125462838c42929b007c4b84949903a16c232ac83d0ca90b2e46383550595195632a829292771ac42ce457d91861c3c2be491b918a19cc59946ff8d62249437f891a925f2c142e2413397e6218a097c133025e16c2493cac30b7116b6099812f0b59247615d8896923714f433b48638aea218a3f2c8bd00da108c3f24915869223923d4c113022e046c3d44913851a2442438c643014e21c2484c34906aa2acc46242b7856e2a72331c8bd166e16bc33145c595e6249c2e248ed8b5e1a22475cb210fb9238e3798aee91a322ec410822f119e283c149476997ea30044928c091886167462e8769083631c463987758d2a313c62b46878026003c3ba457d8afa230a29bc0ed16421cd2287cbf30a6d00f601f803c831b143c0c686188c731e6c183410f97ea1a1a086c8c10f8619fc08688c3014e043a0ebc88d03ad0906446863880ef01dc120489f8f2a29f2017c8bb079e00ba2eacc4f0ba9225e510893a912b2c8c42f805e910f0fb43058ad68193032414b486d8ba22bd4560412395d2048a104c2091581218e57985c510bf2964604485587ca0eea38ec8c30e3a2be2400c09f100120fe0ce8a9c90571214280825e9003056c103849c84bf177412f828e8ffb0d0c1ed825d16f911063d188e486d700fc1b541e5917e079448981e0885f1fd4220889e87db0fb4563842f123a0a1a3fcc8bf013e082c24e47df94a6055c56047dd8b721a241cf87d78b5e1c323e3c821110d0b46417881b05a100f601e85bc8ecb1ed4046476395921d1a16dc2db0eca1d8c14944a18c821282186c09f061a231a3c4c9a111751cc61438ac08d8319cc3c586c0866313ec198470d966a2b02356c55d0f8d0e065b9838114951a16242878f0d7518361be892f06f1047e08f8ac7085e247457a412382462bc4217860b15ae2bd22e7c8bb15aa174458e41778e7605da2e2cc251129167661289ba80bf309402f4581984626ea2bbc9630b9d15d64b18c0e8a9f25442e7453792a2303a1f3cb5707cd0e7e5ab839e87230e44596451987222cba005c391001502260448b2c89eb022459744a58112002a1f6c3ed0d590fd61f68730823f047c356407f90460f941dd407d80fa01fc5bf42eb85d614620edc34f03b50d462f0854e84e31aa41fa410f821e09c212cc25906a111ae3ef88c284b7164c235408784b6021a240c59d118d0cde106833685cf0b0417344718a6e231a1ebc2c30f110f4e38e84f483870d3c0e1436d8e1a12920bbc73d02ed0d760fb858082ef12041ae412984ca1832091c11f0e6103be15f87d681db22f459a862b0d1d029e45f80a7013e28ca053c8bf013e22fc0538471118222ec42a885f10c61c54162832d06120c0c59e834904f209dc0bb84030b2603b445f8715058a0cb4181827904ee05dc43340ed8f3601e424e8589041e07f4076812301de) (q (ReplayFast.packedGroup 6 0x1e720c0c8bf117a056c509409998ae29f201ac8bb1182070457888bb0382080c45d88c3006a028c460895f04ca22fc0e08099013e29fc0c0429d891e06f41ba42039182123c45f809f03c2083c0de418190f622ec4af8265117e129c53a855d0ada060413288bf094e027c43d8707157e0b5c16a81e10216083c23688dd10761ef433588f1125a17e441183c70e6d00d646088c3014622fc45d895f038202640c0809f006a07841078203091e06f2101c8c11186028c45f88bb12be070404c809f03c20994107839314fe129c3a1887b106a1ed444685790f3a12d4249898f09ca014c33f85e6837b20d42bc84b48303099445f84a7013e0904196888d0cfe158c3d585ef0876078441d84930539026645d80a30382230c460895f04ca22fc25380991142228c0c081bc806b22fc10380a5006906f619689a1106a1ed444685790f760e0c27284c304c6126c3ce82e7037a14e420f8aad0ffd070645f88bd02b6284a024cc4f12d201220dec579029b14e41014099829a230c45f80a3013207bc36388ff138a059c0b287a3094e1e720a6c8bb1182230c051895f04ca22fc04c887b094e0fcc45f88c11186028c04c81bd11760704106820112be21ec3da826512561dbc0b48355083e10043d98405080e0c3c0a643f3951a28020e0c8bf013e07820a6c3cd029a0eea0dec0991186028c43d88bf118209043da888d0cfe21c42f7876f037a257c1c18abe837b1b1c45d4035917e027c0ee8034814b22fc05281e0820f22f45094099917a22fc0ad8a1280931cac5a2897e806b081c0ad842d065a26ac01a806d06de012404c81c1037a041c34842bd857a2b1a1eec429139e266c3c28a41087a336c66e83af074e20542a5897914c103e657188be8147231405180f911820f242b2872487172fd460488e3188618ca180cc430e5a1d9c65e88c5189e25a439589bd1452106c4b8833d05ea10ca051c0a3117a22fc0ad8a128147231418083c71182028c07c88bb134215e421d888d117e027c1328316868b08040f14317906a22fc0f08445041e081c56b4301917e027c46180a3117603e4460849903c2083c0d240f9814623141a180f911ca09e413b830113f50af61ee86890a8619f20dcc3c90aca26bc13c88e481f3231446180a3149e0fd45908089110e2d8c0bb873515921d5461d8567117e2ffc5948ae911762b542e882870fba25ec07c81b915e223020dcc66317ea30244718c4303720f1c132892c837323046758495118a1e3438a8cbd16321a7c24283f30e5a0d1427388a111461d9c15e81b90ec22c1c627841b14ee0cf215ec4f90c92240c30a4035840e027c01a40f981f222f41c5428b939e32f43b089b908360cf207cc28b01f106765318a4f10d21cf462b8c43033a1bca145c8c5078e099449640f9918a298c67588c11186028c34f878d1176121409e8c3b1642293c4438b290ba22d8c5748ad5050e1f7442f8c4317d62fcc31b8bff07ea022439a8ac9160a32f40bb87550ace22fc1a280f9189e25a43cc8c5708360e2c59a8ac1062e2c644de872b067a10cc178828b0006150c53982bc883b130c541419d93760672145c99d1886315c460863717d60a1c5ff8b2115822b2c58c89bd0e560a2c19e438b917e056c509428b88660af40bdc0e9113103e646089a10e2a1e844f5841d11821a7c2bc84610cc21b8441d828f09ca154a051c8c5118205ec1e485650e4a23141e488bf0aca0d0c49683b904f227ec44e80a3071603e20bdc8bf013e22fc3d688c1117605ec4628579106a099445f89d103c20d3410784b50e4e19a401f828b134905ee28e8c3b149e0fd45908089110e1cd45b18ac916522ba456a8287117617443ee8ceb18f232f40bb87550ace230c2bc888d118220d466688bf03c2083c10384b5091e124c21d84b1009a08fc230857f0986136c0bd8a89097228aa3d6c8bd02b6284a392c8bf03de079410783c9106a282436389af117a09e44468579088a013424785d7096a2c52319ccbd118a313c3cc873f18ae273c2148a41136e0cf228ec8bf149e0fd45908089110e1cd45b18ac9187605dc3aa856719d62ca45748ad5050e22ec2e887dd118a14743198af1118118ce3318633078e0994496451d917e2c0c3d68c3b149e33ac461851d16c622fc0f08b21110e2ca45748ad5050e22ec2e887dd10be310c5f58bf314c60fd4044873515922ffc5828c79197a23140bb87550ace23041078207166a2b04392896f15fe1a742bc8af895ff313c4b48799068a315c21489cf067a15e45a285bf0e56123c57f472595d22b5414388bb0ba22c841038b351582083c4438b290fba217c6218a63118a0fd40448735159225ec65e81770eaa159c46084250e4a17d4565876115522c6421489cf0e5a26e41a2833c8f5b22f410381e08c672fd43198c4317fe2c1463c8cbd118a2fac58c87ad0e5a313c4b48799068a1cac21489cf16012c0e41a88c096032d1419e4aff95962c6257cc46d10751c9e4d980508a3b23141a1826513a103d616680f489e3228445188d2893322fc0ad8a12834b1a7c3ca8485027a22f44d0843b0af2223434e8835096a250411f848f1106069428e883b09e213ec26184991455042e45f820702b6042a354c317022a2b2a12fc59304bd06064f5818111761d0c1c186a90e4d257e3398821168106060968ad28217) (ReplayFast.packedGroup 6 0xb4046803504ba23141e381b9118605144f581a903cf20ec3f081c18d02075a0d4c8bf013e07040168145037215e4461878d006a0974046888b118a079c1078217035e16240eb83870c52210c0fe86810351085e107816b035e0e1a0f3c8bf013e07820e0c8bf02b6284a0dcc8bf117a056c5094145918a0f1c01a825d088a05142bc8035117e187c3cd809f04ba0234445802d118a06bc0f081d7041e081c340846d10762ad41c389290353139423c84ce834b0fbc1c34145917e22f40ad8a1281cb12142ca825e81c713ec46c40b3890a079c2d88a87090a1e3414980b3035224e45498554813330046048216811b230c01688bf050a026404683d3111a140423088c30f1a13e4297864b006a09bc2bc88c5013e16140d781e1140a08c425a8207091a149c0e04099806a0ca413782850af2023446288c3005a22fc04f827501320d243bf8169058222bc3d98403138a16140d7849d13c2083c07180e5034a12d401f80cf05b20a6204ccc3b149e0fd45908089110e00d446288c3005a22fc5b181770e6a2b2413a8beb0a9e159c242809f14c609bc67582850af202343c68ccd0ba232f45948ae9028a288c56a82870fba2fcc4b48575142627142c2849d00f22cd40fe81f307be0f541078107099e0bcc0d28aef180202642bf8133199a0a0a0a2c02d04ea121445f809f14c600d4194826f050a15e444688c3011a1e3438a88c50ba230ec0b5815b12422cd42c281af07de069425a823f180200fc0dc834f03862814118826b009a11cc3c18787103204c455585a1028906e66278a4f07ea2c84044888716c605dc39a8ac917d6153c2b3803516522cfc52482d50e7e027c0f08201118a09bc2c283d507be33ac6668cbd15d206e42f98ad505960f14083839f05e62fd45778301013225340ee42838222266454e830084eb00d413788c5117e0a0c1a4816905821ecc2018274850723141e388bf013e298c01a832904de33ac1428579111a293c1fa8b210112221c39a802d16c62b240bb8c4f199a174461d8cbd16522ba417c8b35167e0a0c5118ad50596041c1cf8bf50aee15d444a88630e7e25743d783b7035e127403c81f307be0f543f9820f05e612d401f86d508e62494153839d0133313c6218799013109d613783c707760f541ef809f04ea0d141894283918a0f1c04f8035065209bc2bc888d02d6059c0b285650f5e0c5c146803b004e0a0c23942f9917e056c5094285917a03e213ac26f078e0c3c4f083ba811b2314461802d117e09d409a8ceb04ea15e4446803504de31e452783f5164202244438735118a230c01688bf16c62b240bb8c4f199a174461d8b2915d2298c04f8a8d03c206bc1078207096a2cd459f805115aa0b2c083839f17ea15dc2ba889510c60e2c39f8c01011a1b5457787af081504d61e9864b0af2223401a826f0c3e027c3cd81e1035e12d424685250922149c29784610682240451687fa80a309bc0d784b50c3e1e6c04f89b3094e1a1c092880f0d8e01443fd8b6504d601342d385a3086e1ce409a4275917e22f40ad8a12849f13dc4a488d2805b00b401a88c506860f6c13783b282830d0c1ed826f076500b645d88ff063e15e444688bb118a00d434383c90202230c45f880f024a07bc17c834b028223a454283ef0c860a143c68463114226bc43a8275005a0edc0d78a05004a08c402688190cea0d94127428591760494462880f0c3e09bc253879b0b0a06bc5b28a05004a08c4026887510f2206433a8365050a093e09a824f0796205c213882c863f22ec17888bc85f31a1c407834b0965014604e805085e322fc0ad8207063d0aa60f982a883bb2c8454e80210032225c53981dc85ab2bcc2e28021003229cc34442cb95d20b5210bcb21149e1ac405d898900ba14f4073891c83bb039c1b341c1842e0a4a0cec53d06cd028e05188c282f72c8417a82f101461f7a083cb21149e0a1c56086a8814718d44e58978811b33346278cbd0382231201ac0a3006a23041c98107011a2b4a085ca810525041e5ff8a4f07ea2c8404488870e6a2d8c5648b2915d200d446388ff15aa0a1c45d85d10fba2c140bb8755118229e4461839312be028c34a86630de616043b08ceb0d2a230446388bd020e1c2c45f820702d21764211806d0af605ec1ad810a82f7231c45f8169106a1d3c160809f014a2d7c4b94107917e081c463816918f2027c0528c3b03ba0b2c1bf40a3820e230c01a839307ba32ec6278a4f07ea2c84044888716c605dc39a8ac90eaa231c45f816917fe23045948ae90582028c01a88ff118d028e45d8ad50ba2257c14387dd160a29e404688350af22bc4531832d013e0a7461d897b0e7e067420d8ceb07ce0be41a78a6f133a05ec4638423014601b41b1417b966a2b040bd42f9918220d4590888716522ba414387dd118e0b045ff844d05f22cd433c8ac1133a05ee56586f3188626f462b89ad02f62c1a085c06d02150f9e6668908820f00d445f88c702d2041a1eec197117d0e4e01a88c7117e05a423888c4857b2c84527888716522cd459f8ae9057905b6463847102da24521bac96d0fae0f9a16bca7f14e90b5645d8ad50ba21cc2101c795138223420e0c7991886315c1ee41819516310a066cc3b12f5028e03680cd0c26184425a40358302230c0518035117e07bc36388ff138a059c0b287a3094e))))) (q (q (q (ReplayFast.packedGroup 6 0x95c460864110ba216c42582d90526233c212848f095a167c41d83770a82130413d82b0846f028c47f88bb090a190415b88bd04d60a2c429885d117e056415e8579031a09ac45188a1014619041a488bd10a621742f98823046e1a1414983470fd61874107855485b3230c2668442857b027c19542b7918a028c47f825e855322f4149883d16d2186a145c47111fe028c12f88c484d71b0c14580a3117a179413587e3041e283424e426b851609ac46080a310ce22fc16088ff1176027c1968135118604f62428641117a22342f28795027a063414e8292854f230c3ca857c85170a2c0cb88be8517231405188ff04bd09ae36188c301460a2c45d880904d622f4153802d15650a9e40480a106550a2e45e80a304d6230c5628a45118909ae1358471118909ae13588c301460a2c40488bb148a028c32283ab0ab10a2e3ca84cd0f022032135c2c104d50a162bc864b0c410a0e2fb88c484eb0f541df83ba831b22f42638627031909ae1378a5d117d097e25088ba84631304270421795fa22cc2dd804c837307bc04f86ce814723fc05141a587ca25f2051c1b901460d5419d40a38d8622ec00e88c31016085c2fb895f03722d8c6668beb149e0fd459080fd01122b541f687350e8a2b242a78c3b0ace33ac5948b35167e11c465d88c11802292416a80a318f2072c0d242178d8622ec00e88c312be23045b18c3b18022fac52783f51642022456a83ed0e6a2b245248b29166a2cfc16a869501fa1d142a78567101606e44f682cb0176310c10b8c790396069210fc3730de1085e67587611552273c21c83e708e232ea0e5c8bb104212140718ae5095506e645f81b9003a22ec46181cb101609cc54641e7907628740f041dd917e23a426a41cb91862cf40d441b993da06e43bf88bc838307f44e241b9806a22ec00e82c103721d0c0d441b996ee22fa0d4c8c30bfa160c40541a583fa10fa035c3e100d506761a589d082f70bcc0bd82b6828b22fc47488f2828332f451088c4826b09cc34f8302803b27b400e412f83d60aa2051cc4f17d6300446085db18c6319417a80a30ee61c643448844817730041cf88cd0175041e62b8019156d03f604484a481f300fc2e340e5919e1702059c3e5023902661e989f6811b03f42f684ea80a30704147402d89fa026200ec8c5003a065c45f401d918a007401a8140803b00d4137802d003a01443e287c3069e230c462808d07a6118441d89f107ca01fc1dd83c7105602ca046c8bf117a056c5094051805a007401a826f118a230c046888b00a215e41e980e50c961e5405984f90a5e2ad40d740e5907606bc10f89e68167007401688c3117e04d44624051917a22fc0ad8a12803b22fc04f801d00a2213404680b30af200b445f8035024a21843e18169118a0d24445826f090a230c38783b307ca1b0c24e8b730972083c0e5846d096a03d441d812e8167007445e86c280a300d413788bf118600b4046888b003a23141a4816900a223fc07c88bd0af227ac05988c5003a0d2401a825d13a102ce4e281c9096e07f411880e5016503e600e877f118901460b483491116230c38780350c3e09bc04f879b03921b0c24e88bd041e15e40eb846d0d0220ec55a826b109e28d200ec08d11861a54666802d0ba230ec01a8b21149e221c59483f501121cd42528ae9028a2fac3a2801d0f8633ac45f812515aa0a1c2dc83750a9e159c028819d13d62d8c230883b0fba13f409084770fb62fcc099803f0aea03e404f832f040e22d207ccbf3180230245318c3b118632f44628b21149e2cd437f810718861da40ee8aa90e5a2c1c518833d0afe0e94219804b003203e20cec0510af230ec52783f5164202244438735094a05145f58745005a1744574801d006a298c45f812515aa0a1c59485b906ea153c2b38ceb011a222c4618695199a32f463c809f16c61f745f981330aea06740ad8a12833b2cd40838aa718862aa410b8a6d0516300466d8cdd0e5a20d414e8a8f102a26740ce40f981d2106204cc4fb08c1014645f88bd02b6284a00ec02d035201445b188c3011a27ac2bc838d117e05145f58a631876231401a8b21149e221c594826f003a310c07c8b35034a2cfc0f38098803b30ec52783f5164202244438735094a05145f58745005a06a40288b631592153c2b388c3011a1a545748b29006a17442bc838d180229240dc876104de33ac4f588bf14c6333465e88c51552106c00e88bf02b6284a00ecb35034a2b5408381dd0e5a2c1c518833d19b63374219881510260e9c29e8b11003a106210bccbd118a293c14385b905aa2aa4536828b19b63374396881510260e9c29e8b11107d079e165839e83bb2c845278a9d03ba262415d89cb15b1069604f83c903de1b1c0f381af034901466758b21149e221c5948035187602340d48579071a30040a288bf07ea022439a8b6315922fac52481b914c60144621821702b6284a10bcb35167e085c04c40519876293c1fa8b210112221c39a84a5028a2fac3a288c5118600b4046888b117e06a401a809f16c62b242a7856718f215e41c68c0114c61a5466685d1197a2ba45548a6d0516336c66e872d074e205440981e1162214f41078207153a01444bb4217873e0af4165409997e602620dccb6305aa2cfc07c8b34835322fc45e815b142505160a2803504ba23141e38444828b) (ReplayFast.packedGroup 6 0x6fc0368211038a01241fb835f04ca0124035815f062608aa001c303117a051c05388c510f61ed43c687e5037e01b410881c50846042402482c1130a05840358003005e2d5404a835f02be0c4c1154095918a0ed414586b905c501964618065012a22f417088bd00da108c45f8207036e27140ee818506c224fa04ac035117a01b421188bf040e06dc06b818b01360254304893e80cb0bc446288bd0606108c036810d0f6a21ec5aa80a70f1a22fc16088bd00da108c10381b7038e06c419a899500ca000c145828702a6233c43b410d90f622f44608035134222fc26686410ac20434103844f036d0bc645e82f111750a1e145828705250c8e4cd8270821b043450b431f8bee32f2005c39100150c5e28c800a8607012456d88be8603249c476870d073d0be6010801914e5058645e81610846297a09dc43702750bd6461888512fa11620bcc8bf02f2025424e42d991821e8434642cf89fa03d215bcbff11822af415b42cb918a1e3459c86508463043c4a8405f846222c402f41ab91861e3426687170dce110c32084cd0bc606ac2ad86250c0106ae3c684fb0356098a0c0cbff03010af61cc8ccd116d0ade31b893a856318dc55b42a99176233c1998292850f0a1c46142a3966a001a145cabb11850a1e338876d0de9095e088825681fb11fc07e40558586059c02a408d918e03cc0464285802e10aa13dcce5167509ce671872e84e3338c59d426b97ea15d2130cceb0879097e591873e80bf017c39f425b8ace1cfa127cb230eb908c602f876084072b0c32c41b98a0e16720a7c34f076903e6107814f01f1001e00389ac8367093c45d41a98406230a06bc0d7117d06960ad81b8831b0c3c130418387b6069205bc88b016d05ee598801c820b13f408241738e160b3a0acc48b133d0506442813d91861e3445d84cd0c82158409c85e10c021894455847f128608c441d410b8216230a09cc8c3110a1c4c532413182722a5a095c8570bd617a450b866b04e1049e2f28625119503f6246812a81eb11e4401409784ba0f6c19a8097076e23a4146803b004e0a0415140d7917a056c0db818703c5012602488bf02d222fc024815b01ea230c06b88bb1012028426688c711021e5402488bd0a8e15e444680e9136622fc44e8295014a2b844ad40f5917e01240ad88bf118622f407a88c5118e223406b8881009205ac0b281670f4611042538b6481eb22f4461804902d61e7446388bf02ca059c3d184a681d3231c01681b481cf231c3da89d481af012406b88c702d222fa06bc01d1186035c38a804902d622fc0b4815b0f3a22f206bc0d713da00d206bc049117e05940b3817302b622f400e816b05ce2972059c8c701661aca051c8c30e1e21ec07a404981d222ec06b801d0092028c46380e7117a1d0c0d440e7917e027c10381e08167262c1fc4049809222f4509404981d222ec06b801d0092257c4614049917e027c02480d701d2007445d8821090a028c46388c1065e27b43748b7704de227c25788c30992130c05d867310161d6c35b88cf11761d0c460826f013e208424282d3038228f425581270aba295c2ff80b300a102ee461887b0d31012663c8b6317d6293c1fa80d7164203f4276808901d22b541f687351592153c594801d1176208424288bf0146231c627809f13da2ba401a88c3187617441438b771426056443d867312be159c2dc88eb058a2cd435b88a5180233ac5f98969138a12740e08079059629240f9820d095602ec2ae87991886295c62b8ccd0bee039c024817b137104ae29888250d5503a645f81ef13890146230805081af035c52640e7939e10e44bf85f70679035e05188c701ae039c45e878f1176190424282310bca230c19184cd110219b43338a6712b620ec1a881b311ae183c32a40e7917e027c51140d79426230c0c188bb117a039c05188c7111e1794320812b0f8603a406b88d709b620ea074c8bd014604ac0c188bb01d222fc07388c1013e219c2bc88c70f8a223c09e891909b6248c24e40e98146231c45e80e7111e22fc37488c3099a22044a78579117e027c3a889230939039e5098c4f16c62fac52783f50306173c27a84a509da097c65e88bb0ba212143208ad519d604ac63c826b0146231c45e8b3501da1794564854f01ce060c05188c7117a179445d8641117e04ac1a7826b144e09bc0ac809f16ee230c16284cd11022d6c1f484430766127442883e5041e20c415485790261039e4608bff0c6e2924591886715d20a1c56189b117e6217c06689690f3210a44e7833d15e226342ea88c314c62c643ca8677031a039c074854312e222640a08c571876310a0c1c12b069e09ac1e488e50aca09e44d7412b942609cc460827b1176190445f80a3118e22f42f2825b013e219c461888d11021a7440486d7030604ac41d88d7027909ee45f809f144509ce45f88010146231c45e888d0bca22fc46188810dae09bc253426b918a097c45f809f1445095e08c85e5050908de3c1877b0dc1028e36180a3117a08dc312826b0516217447f88bb0c82156c1c788c2846f22fc11b827304ae230434f8a8c84af0adc11b827304d60d2445f88e5117612140518641117a0a2c42c825b02b20af411885dc846f08dc46088ff117612140518641117a09ac145885310ba22fc0868867013e0cb41608309031a139c22f86bb106a)) (q (ReplayFast.packedGroup 6 0x230c024826502562314068412b918604a4463800313ae027c54c412995b6012207ac8070cbd01a6463888100d1034602489d101a203d2090c5f7014d03d6463800300921ebc54c896281cf000c46381210e1e2204240812b01cd01a600188c711161b1c03440e98f1a22ec32084cd0a2a07a2063c34913a1000e4f68003118e230c07a88bf025e051c00e887b0f6a2234094846302d6043445d80e90092031c46088a111461e342bc83c704ba1e1c09e88bf0006231c46180f5028e007443d87b5111a04a4231816b038104f659c8a05076d04a64618003118e03d40a3801d10f61ed42bc888d01d2031c4608335009209740948551027a027c36384a70f3622ec49481af147a1fec25a87d30f9a1f442d688a51351051e00188c71186223444085e5027b012406388c104ba000c46384a70f5e1b5a097c003118e223406388c1025e000c4638049018e230412e88810bca129c5bd412f803a197429d82c516ed03d645f88bd100103a64618003118e23143da80e90e2a03d4495879d02d6043445d8003118e23143da88c310f62d5445088a30e2a1e343c187870ebe19cc4e081ad0526260438085490fd5043645f81ef138903d645f88bd040e027c0f040d79186231c38a878d118a21ec3da84cd0272190406b85470ac2030437388a311420a3c57382cb142e098c40d84631192092c10d852881d322fc07485790006231c44688c3118a21ec3da80c711820cd4024825d02522ddc04f84a705ce1b1c49488bb147a2d5441084a304fe0a240d4859908e61f8457540e9917e22f404f820703c1038e1a783ba81af230c46387b50272030423440a79336265c05340c7917e043406383e3009204bc1e3825d076d031e461812f0006231c0a380d70f1a038c4638715018e1e2409340e3803a220407480f501c5035e024810d04ba000c46380d716ee027c253801d05ce031c09e8a3d037a22ea0a3c8bd02b6284a07ac0f50211051602483c7076a0784068c0d1069a23a2097c9ed025e000c46288c3018e22ec024810d04ba231c04f84a70f3a04f40de8a3c827b124c3698a7b09c904be45e815b14250086010898905f20822093c8c70f76277202dc77900b5043608688c301ad04364f680348213230c4638881036a06ac23040e380920f1c45d88f903de27144d7817f0a7d035e00188c711020124132809f094e1ebc54c86d706e6223445e815b0da201b41038187036d03460ce8048818f231c024826514121b1c253879d1179014e523805280b709844e7805b075d03063c682ce814f09c41398a9480a701940298ccd07320a0a04bc049002e2de204ac8890a89014e3be805280d3012413283cf118e129c0a786d680cb2b443c28261075e152c138827b063e22da02dc3230a95014e130827114d5000e024800300a61b62017c02f02d222fa017c78d00920f1c1a4877f117a00bc23f829d014217cc4018034805f1dfc45e847111fe01241e383490812029c3c6805b005e22fa02dc01d099a190409388411102179422182b302061952002c689000a0c02001c00302d222fa001c0031185014e13280488007012402d88c104ba000c51d823d16560512001c2c1012a016c45f80030af2230419a804904ba0c0c3c688c500a622e403485930b2a271406881f303d601941f283d507be27845088097069e0d7c1b088e903c2083c25a803f08e60dcc1fd8191018d025e45f89c503d607cc460833500920974576815d131e091c177829f012e0ba2032c0491182097403283b280d3014c45c805b117e000c2bc88c1118a01a41f283df01ae0d3c0ae82470181035e02d88c100d20f7c1ea83e5117222fc0018579066a012412e80d706be0d8447489c503c204bc4e6820f007a11cc1b983fb03220e8c0c640d780b6230403483df07ca22e445f80030af223140ae82470181031e1d1818c818322fc4608335009209744e2812f053e00f4107809f03c101a6024805b117227141d68065917e07ac02488c104ba0d7c1b088e903c208341db83c10626057a029c8bf012a016c460833500920974181878d000623143da887b014e1d0c0298595138a163c4c781f303d601941f283d507be075c177824713220ba420a812f012e0a7a032c049118209741d983b706be0d841f883c111d20cdc17781e105ca01a4063860905360a044d24053918a21ec04a87b516aa000c44688ff0af2016c460830300a60f941ed8a0503ae201c032405386062314001809510f6029c3da8b55111a15e402d88c1009209743c680c106be0d8445f88e911fe231452581c103ba07843db8943041e0a4c26480530bf5030602483ac812f031c06081e080cb1d0c45f878d138a07044a18293043a132425e8ae700c9025647f88ba80d71e344d087b90986110c2fc87c90551016e433805a80cb07d4147405b917e0b0418188c5000623fc01788b9033e22ec4d087bb138a070402d806501c61ee2032c1eb106a23140248a6f00ca045c04a888500d5025601a825d0f66027c18781e113c208344ed406b8ac2178432a4065906a29bc2bc88cf1262255c0a985170aba197c2c880350c0e1b540ec405b906a11fc212829d1076028420e402f917626842bc87bb0f1a012444687b510f6029c1c184e5027a0abc131871d10e200d433a88a31142016c04b814c8007230c16088bd00ca108c08487e50006) (q (ReplayFast.packedGroup 6 0x44c2f2888d024a238444086d712b22a8c52288c5021225941d54047822622ec02380f5118a065c08980470c4a15e404985e5111a07c426f4047808e22ec46181970df9011e3ac80531176011c461826f11c2044c2f2888d0f562314049832911021b5c3d7831b17d623bc5748ad5064e182c28c85d114c62bd410183170c5603344b684310a9e147c66681af197a30ec2bc80b702c2143c0998a1501360144627825b00b6014c089888d0bca230c440826f11c21b5c3d788bb0af2024c400834f16e60fe44518783114201b202dcc7900d610a4466805b053a3002028c05304de230c47081130bca22343d588c50af222ec049832911021b5c400851f0f860d3c0f38050808f014c461826f0226238403f89591546011c060407f822623bc12b80531186220413788e1111a179432583290af2024c3d586d7118a06bc25a831b091a12441498aa508c10146461888111de22ec2a381130af2014c1378093063615f40948827103a01fc06b812f0c520144326833f0e21014e02980d101da014c08980910c4a15e44468b2481db231c41b891481a3024402988c5100e157c3d488c711861f2c4428673069e122441b8b728123014c048816d0122034402983c90aca09e44d740d1822622342f2805301220f240498915029e230c1c489c8812302443ac88c68123230447788c50226024456988350af2014c04981f707de1794446887d0f6a09041738247065a0bac068813511861bf43398ac50612243c498845f0bae20a434986e281a3044c4f78a9102f102464628053012607dc1f7812d01da014c09688c50eca23bc4608835022615e404981f707de1794446887d05ce0cb409a88c301a2024437e8673158a26cc13c830902e2187411f865701ce1a4c41189530dc6040c2eb844a81db231c1aa817506b20cec186838102d603b2048c8c501a2024c048830681db04ec4604091918a230c029812d1182024c496838910460242068c053025a230c33988c10d3e17f43c584cb08be142c35f405380a61d62066c3d91561014e08988c70bca23bc5748ad5064e22ec2e88417062e2ffc460862b01262d8c0768ac908621d54446857915e2298c05b8b0502fe31e406684e317d6230c61d8637119a0c2c02f8ab7197a0344214805311762304463829d054d014e6278c57028a273c02989b9053a17d20bfc1130af2231c44685e5012605fc46189e501a208da0bfc113118e15e444685e50126189c0f884de82f3231c13287af08de06d20b0c8c3110222342f28627126a22b430c40b796c61a240b080b681db0c9c20b80ec81231e9c46186731102024458684c50d42281c48c4113926a22f2083c1450226041a0b0c9351669019661d88c30e5a1d9c4e7876b13f201920afc2c7045208920a6c03b0055051e45d8ad510d9041e6278c3b118621a439e8107113103b628c893501d9051661d8133119a30ec46188690e7a286c2fa41299176120c2e688470251050657a8300808723141e48101008622a2094c129117504f658d886f07560d3c4a5410991861e2c4e08673110a04243df86ee82771a7c46186730f1622f440886c10cde195c265846b0326153209cc16b05f904c64e18b73004b01ec012412f8b9a127c2458a9a82570f6c16f412989062d42084c8c30f9e1c6c3c5867303a103a61ed82450239030644080c101d2208c2f940e98f161a943338b0c81cf117c22b86bd091e28e206bc6470a3501ae627893b04be01ac4e7873d18762ae2068c62503e2137a060c4ff16e102de0918ae911762b542e88af51561026e4b8857f123e251c2e6820f15d501b645e868503e20d1c26f406b8852029a034caa90eea1d9a02dcccd0afe17d4434805a805f034401788c300d222ec06b804900d609740608109117a081c0a2406b91861e34001870b118e220451a84cd088601a445d80c1021222f40ad804901ae0f1c46786411082222c46086830f4220d4073806d027611642b7855b03b60dec217881516a606ea017c0d1009200bc12e80b700d623141a489d080d7012412e88ff1176000c461870b0f1a133444289f50bf6158451a8a0b08b2233c2b785910c7a01ac1f28a3f106620bc19f881f0e3e1eda035c8c30f1a000c3858885146a012412e88ff117627d446784cd08b21584505856f0b2217c403588bd08b617ec09c86410136012412e88c3099a000c41187c910ca0bd204dc369013620ec3a48330816f0344024802f04ba23fc45d864111861e3426680e9026211fc45e875300d623141a483b480d7230c45d80c100061c2c0a0402f8092099400188c10d06230c068878d106a1e8426688ff1176190409d8129117a242c2bc88fb0d460124017883b13a204e4462402f81a2230447f88bb11861e3441a80030d061e84266864102760b6405b806b005e2312094c04904ca034400188c111fe22ec461878d106a1a0c3d084cd0c8204ec04d80d100060b6446088ff1176230c3c688350d061e842668641027602dc035802f1189026e10381690006230c385878d028a07840f489c502f2231404d8803032a221453a88070c12169451a856f084224dc1fe406b917620d400188c30e161e344428a75100e28d42b7806b11e902de00188c30e161e3426680b7118a04e444289f50bf629d42b08807146a233c3a6856f0b2217c419887b9051e20ec2b540d18252) (ReplayFast.packedGroup 6 0x9400b82c5065a140a00bc5d1117600c42c3802500aa230c50f8027118e028c0498afb002e040c09f810101ee23143d1887b0c5e10d43cb80c6802f174445d80310b0e028c049813900b2009c46381f1008e01841f78017081a06640e98940802f009401388c70146011c2e888bb0062161c03088bd111a015400b88c3012604e444d88b30dae0d3c04587a3088210d45b988c50f2e12fc357850b0951022e2e888bb014607c404980470062161c03088bd07de009c463888d027201640b28285034615ec0e9861c8063174445d80a3159e059c0b287a302b6028c04985d1117604e404788c50062103446186730115023e15a81570ba222ec05188c312220f24047815b02ca059c44e87a30d92089c1de408f8146174445d8ace80630ad401888c50ba222ec05181f1008e2444021834b0d9222740cd4031918619cc01880a30126174445d81390226023c051800d0f45023e504808b9186009401388c70146024c0f888bd111a0fbc05c84350f2e193c0c988908063009c463887b118500960128027118d009646180310ba222ec04580a312220f2436483b50772024c1ae80250b6900c601388c50f6a231443d80a30126174445d80a306ba04e445e888d08c5005e05181f1002e23142e883d0802f028c018800f002e135a018c08b08aa045405189ef004e231c2e888bb00620f3c09c835d11ce119c499862f117a083c1f2888d0af2085c58b408b8146004c00640319176028c1e78031020a022c04780eb025504961f18b0e822b1f040514109918621ec4fa40a38212000c4598afd15f6174c051801c8213009c463410591860414001801d004e269a082c10513e503b608980ec820b1744461816902ca059c46381050f46129a082c169118e056c45e888d01820d3c0b3816502d622ec05083f9118a04041e4891312c201ec09240c7918a19c412486dc812b20cc04a40a182d2231c0b5815b014202ca060c8c702d6056c32180a1911a22f203ec723118d01e646287b511ed00865908020802b230c3c6870b00fa033400a81311176000403c80150eb101e6463887b13ea233c2fe88bb00f2130c41d407d80fa22fc01388c6812f1e9424684dd0a5901f600a81311142228c03e8001118627ac45d847f022a04443c6870b119e1d0c41d828f00f216dc24585fb0c7e142419f84ad0f820934097407d926a22f200ac015012e04c445d88c30e1601f4463887b13ea03443da888b13ae0304468813100fa231c46189d702d622fc45d800103fa031c08280a115ce078c3a189e8820b04c445d863f1186034403e89d7118e222c3da870b10f627d445088a30182233c3c680010212130c46388c3117604cc2458783020904ce59e828e8213230c2fd89b5067e14e40a482d0818f04c445d88c301a201f44638821126d03060b580170022000400a817d1076042406382630986030409b81c1150501f609988bf02d2004400a860911861e3406880490e1604c445d801700020b2411e86b504b22bb433a807d13ea163426188cf0e9620ec282815d1142228c4c087d9058e1ed4461887b00220054304878d0092057c112867512ce1ca42c641338022005430486ea826322fc095c129004e231a094c017002a0494462812b13fa04a2095c0490006177c1af88c3117e07bc44589870f5605ac4e24129917a22fc4468125118a230c4c3808511fe04e43d5412586962392006c00d002a11ea08cc02f0069045e56e82ad0ded008655b802100a5031e46288210f6d01e6285850d0b6d009e1608a2f004e2b6c0244027945e046400e800311860db40b4809f13da23fc45d8129004e031c46f8955041e081c45e857900f217341a985b3022e114a03cc027025228bc47f801d1176031c4aa8a370006230c38580d10092099404f830502d201e208bc2630aae29c2063c027025228bc47f800311861c2c068804904ca027c1828169003a2a1c117807982a6045a013c129145e23fc45d8049013e049457b830f01a20994461830502320074001836d02d2164c0f0883b00f212e40638a1315ce083415784c3117a1454288815513d6054c2438651004e24344ef8405079904a651788ff1176208400e4117822e21ec53a4125945e05a401780350ff1047e3998823076901ce462807301fe1832057c0af1345046616088bf02d21fe445f802f02d2070400e803516ee230c04f8a330395034608880d0822f230c53a810b081a0ea433d821f07f5044e0b289f28213278c0954107823e2ba42e8814081eb135c45f404591820cd4022891f052103b613c8277113a1e8c1b78057074503ae018845481cf083c0f1407380e6062200ec02f0039034646180030e161e34017801d019b045c08c810a805f22fc4f6802e81832e0400140b7841e081c4a0409b84e20af413d409184522862036cabd00d901fe4978a5915e501b649d8aa1037101ae574814680cf1d6c34d405b919a313c0834053957a08c45508ab680a308fc073404780a6230c023805100b6291446288850ce604f202dc04700a6230c1378113118e1794446812511c22722028c051118e011c0ba805304de245c4ac8a45118a1f3c4618673110a1bf404982c1164e0c4418c811303ee0fbc1e183290af20bf447381ed0cca077c0b5820d00ce280c000823d02620ffc48d80eb0d4e0bac0b98a9e80a3011c02988c304de)))) (q (q (ReplayFast.packedGroup 6 0x22ec04f8159019222f410381e080cb000c00e88c3024205ac5b1802d14c600bc5908a4f14260a8c032401391820cbc0248265003a0274001813d169a099c4e585af055622f42bc860308e600fc00985bf078e1f8209fc01d027e000a020c02d14c600bc00e8003149e010440288070a7a22fc00b805915d22d8c52d8ad5027f1b1c09088c280b32304001802d013e0cbc4ff82dd10d5010600e809d000604f43fb88bf000600b4024826500b22ba433d88c114c6007404e813d005e293c00b80410306281429e8579117a2cdc09f40418006012413280590cf6091c460832f00820a841528a730e422d8c02e411d800619ec12388c10092099400e809d023904fe0d2844880bb005c574802d14c600bc5908a4f14a6296c02e8ad514122cd208ec7210a7a0a940c1811c80bf24ec02f402d805a22fa09ec03508b904ae01a812a804b00d40124109806a042209dc035027904e601a8213118d02de01a80b7118d019601a8064822300d408840a7806a029a059c035016504de01a813a811b00d40464135806a04da099c035026904be01a8132825b00d40964125806a269a090c03513ad045e01a8124822b00d42754113806a0452083c0350f55041601a8112820700d408240f7806a190a075c035020503a601a80f6819300d407540c7806a031a062c0350ee102ee01a80ba817300d405c40a3806a028a050c0350141027601a809c818700d44ec4097806a1b5a049c0350d65023e01a809280fb00d40474079806a0fe2016c02d117a056c526402d805a01e446088bf00fa2dda04ac035199a019203ec8bf028a01f401a802d028a192c162807900920994001801d127a0b9c21a82d3118604240b580a301721e6c2c480cd012a03ec0908097006a0074403855d10421f9c4634097859a27b42bc80e9091a233c2b885be812b00d445f80c501d501f645d81411445015601a8049076e16141d6827d00aa0e14150407980060434461402d809209940168003021a230a030c16b02b61482016c0351182007400188bf0f4a13e403e84dd013a1174024864b0af2025c04a81170192030c0f788bb005a03240618003117e19ec3408139020e0312016c7930fee1ffc3fe882f005a00d400e8003117e07bc45d80950c961e9427c807d09ba03ec24881070a5a0314097806100f100b60a985330a6a04bc2318447005a181409f86ad05b5054e1b5852c819300d400e809d000611742bc88c1022e28144b580c8818700d400e8003117e050404e845d0af2230408b8a0503c625ac061402d806a000c03e845d0206185c12a813f00590506001816b02b6104a062c01d03fa07bc45d88cf0b2a1bb2061c0c3018a0a5a09cc03500061a0400e80eb13ae230a083c03500061e9427c86df092203ac0838412822f007400184f9012e03440a94107806a007445f8139034a22ea07ec07b02c503a607e811680bf017c46140978a62025a055c26d0261020e04189be80d303a4460402180d2230a002cb21107200140104081810202ac14c40cb820e22ea04dccbd118a291c534809b0281032606580c882ab008c00d85210c2e05ac52a414f84b622c450740139976273c20d8ccd118a32ec2fb801282531a243828b61002e2b02086c10d003a00d44eb816b025222fc4778a13013e0a7445e4129917e027c00e8035138e04a44ec804904ca0b5a094c049003a00d404e810d0aba201c512814f0fd224b4094414f84ca0122086c01d006a275c0b5810d1175004e3bc832302810036009800d117d03060b480c08283050401a8260824f1e2c31c40978c96025a088c0a1024d01ce039801c819b0444066402983e200a2036c06d056d014e029818082931cd40bb8762828f009c345414585ee0bfc17d8669117d041e56a8106828305041d74047808e00ba044c02f1642293c1fa8088828300d42a5407980f2231a012c025118d042608488c6827f13c4463413d911a231a04ac095118d04ee0f388c682732b3446341378db6231a09ac6e9118d04ce0e188c6825f166c463412d8cb6231a095c69d118d04a61f588c6824b144c463412191e2231a08ac46d118d044e4a088c6820b194c46341038b16231a07bc4e9118d03ae27288c6818f1f0c46340bb9092231a05cc5ed118d028e2f788c681431c54463409d8f6a231a049c8a3118d023e45088c680c319ec11c4043803a22ec0fd8042804f009c0b589f2805b231c23087b0804f009c49a88bc804f00b444688c7004e22fa016c7870f020184359802d118d022e3968338804323340104061804e22fa026c0dd12e9005603088bf002a27cc0b281670f46009c46389fd117a22340498a8511fa083c04589ed0af2013445f8015004e231c4fe88bd111a024c54287ab1185013646283c90aca06bc2da814f11b6013414e88c0811722fc01388c70e2a230a030c8bf004e231c03087151185018645f801513e605940b387a3004e231c4fe88bd111a024c54288fd041e04b449688230792231405987770f0604a407a8295118617f405d89c10ce621ec0d38205114e05443164059824a2d2200ac9ed002900d601388be802b00bc01a804904ca007400188bf03de009c4638723138a027405080151139015665d88c5199a0482018c05707ad0096387800301260e2438780ed0005005e05185d1117600c42c38055002e044c3d140178146) (q (ReplayFast.packedGroup 6 0xce45f802f0025005e00688c100be019400188bf117a00bc019400d800622fc006816700ae0f5a006c05f00ca09bc00680170d9200d441183b4806b000c00688c300be019445f8085065e09bc0938017005e0a3436481430cea12142774033802600c4013800108ea032200bc8c312be2312006c003117e021446181f1001a005c0b58588802f002445e813b020d003600188bf00be09bc46188c5001600bc042832f024e07fc1b7801300621e0c1a58235047a050c00687ef0cea005c00188bd014622fc04280090af203ac0748113008a01bc0a882e9040208345a34017800622fc042832f118609bc093805f00ca00c41a581430cea21fc11e8001117a04ec00b883b01e602e42b9823f044217244678a57018a090a00bc003065e02140098031000220ec001802700020d2c11e8143051e19d428087d510fe00fc00b403180062274018828c8017000c45f808503e2002c0b58588802f251c15c40138006021419689b306de004c3a0889d1615004e3818002801b000c45e820f0c962414119823d0089002e00188c500be03d42b2800311862ba402f806500da2b5459a88bf008e2c84193860b107201ec01683910a6e2d8c564800d005e1e8c04281e10402002c5f587450a9e004c60088c5077e22f407a82bf11820cbc50181d51876292416a8033104600043c5813b01ee0d3c0ff81f105e6050c33a8371063a005c00c8413006e2dac148401997d62d8c59a88bf008e2c8456a83270c1620e434488cd156e2ba400583910a6e1d14564854f029e32f400488bd189e016c20d8c57160e026c219872b153a294c0358a63006a026446340178006011c0f8801916d6225a009c003118a0efc4118b63004e22fc02381ff197a2fac5908017166a1a7c0a38637025a04e4627804b158204a41798a530a1e30ec08789510026093c62b8b070836026c219872b16321b2c342407b800622fc04289b300be03d4001406d8006017c45f8085002a27ec00188bf010a26ca032c003117e021445d8015136627ea01ec06f0af20bb401e852701a9013600188bb0b6a0f24098834b01f9012e45e8b4b169a18d402586310c76188c4138496806f000c06e88bf010a22f44608335006e01342b4806f01d1017e02f8065017e0292032c05f000609e405886e480c7000c45f81f1117a0fbc0de405f91860cb402c80111181017600188bf010a22f403780d501b213642698495041620ec0724011800622f40088049117e021400481f10276041c462891113da0794578820f01d213440de405980060cb445e8011009209e445f800903e204ec48b88bb020e27b40f288c5041e06bc2bc80e9096a01bc293808280ab000c0f881650b110126001816b13e5010600180ab11b500ce364828d0d9a08ca017c00302ca27ca016c003010a08340f0402582d6162200ec16b0209002645f80251185001e00e802f11861e2c1968003117a04ec00e807901662314019867501260d3c0038675081a0104021878f063a1ae401688c107b609bc1dd40078af2103407980f10bba0154003800308fa22fc04280f301e2177415a8269123e251c3c7820f016e00fc07c887f063a16f410c82530b5616a4467882700b1001e14a88bf008e07c443f831d04a21ae4413805d01c2037c06e8049057605ec07f889d06fa01ec1d0807707362abc46180e310aa0c8405687f50206001c116804f06ae085400480d70d890176001801d117a04ec0598093069e01e420680f301e21774462803300aa11f445f808500ba209c45e85790276083c10580b701d208fc129806f019e00fc07c85bd0b9616ac2d48059119d017605e803f004e1f52017c8bd027602cc049834f00f2103401788bb052a01740018027028611d4460405d800622fc44e89f280b320cc37d81b280ab000c45f8085118a011c0f888bb0086040406d80630f220cb405b80d28067000c07d80f101e622fc24889070b8600cc4c94049800622fc04288c5052a07c401684510102089c05f889d03c5010600188bf010a0cb44a3803f0fb500be4628101130500b6001802708e9007605088c2800f000c20881f88007007400188bf13da046409f81331176001c01788c3021203440928121005a1e0c3c3814110420aa2017c007117e04fc45d809f0006078410388bd0af204dc461802d803a000c092878306d9001e0178b2101122d8c527802d13da221c0bb87351592298c45f8119027e032c2bb800302660cbc00383db0092099400e8c790c3e230c61d8109021a30041ca823b125e29cc390814f00ba014c01089cf08720152003c003000e04344614013856209ac03f8020800f22fc02c8007118204fc45d80030266007404e88c30212030c09281210f1a1e1c3c1836d0282042c505855d0f8d001e600802f1642022452788870e6a2d8c564802d14c6230409f80cb160a012434b814900822af402f806d15d222ec0018133003a31e456f88c3187604243cd812100a6033401088cf000e2304001802d02660074084813f1176012456f879b019a233c6008a63005e2c845b180cb0082022452788870e6a2b24582806d1876014c01088c3024231e434b8149157a017c5748ad5002e3334403853d00260192003c013000604f400e809d0fee047463c88c3024205ac5b1813f15aa005c6008a13005a298c0178b21149e2cd400380948283) (ReplayFast.packedGroup 5 0x7c402b80410d9a01ac52980530042106c00e8003029a21ca00ec01d0f160fbc0018009117e011c45e813b02aa22b405d823e803f01c40e78024801b231404e800c803b0aec50a8cbd0036007c1d88c0111822fac54e808b014e33341ed80690686290c2ff8b4f0cea1e0c3cf4019800622fc042800500aa230c0268047000203fc45e88c10af200d409d864b02aa149c25a800700ae1b340d74007800622fc0f8804700e2073c00e4005800622fc023800101fe22f42bc88c3001204ec04680050c9603ac0aa85230a56177408b4005800622fc023800101fe22f44608579066a021400481f102760014097834d00e2039c02b81550d921b34037803b0dca02a406a400580062d8c45f80470002272c59a8b21006a298c09188390d1203fc461801f001207c445e8043000a068403b807502d6030406380070006298c45f8047164207c459a806b079202d40a5400794a6001c00188bf03e2011c00081a102d60e5c66688c3166a2c844e5873b006a2ba41c8868f16c62b24218874718763004497814f197a006c00f83b111820aec00488bd00a6008420d80a70116009c01984bb17d6224a003c11510760a5400380371139001600188bf0002007c02188c3166a011c59089cb0e7600d457483910d1e2d8c56484310e8e30ec600812310721a24497814f197a006c1d880ff117a23042bc82bb010a00240f8813b0c1a0df41bc88a917d6208c33a8ad50f160c7457a80050042106c00c816b019201c4073832102aa1be40c985968033000c5b188bf008e00044e58b3516422ba41c8868f1592048c41c8689125e22f45f58ad515ea0014010806b14a61e2c18e8cbd0576002409d80f7022a031c01384bb142a2a7404580a7199a1fc43f68a5700020aec50a878b063a272c35b84830bea0a4c0338018806f0f1c04840358f82000a019c003078e097445f814d0002011c0f88087057e294444e80168063134425a4025800605ac04280b703c1004e00188bf16ee0afc13780130586016401d80ae802f015c0384001800600041328315117e017c00b80ef1139005e00189f28017002445e813b020e05ac001800b117a22fc04281f101ce044441a82230e11003600180c3001222fc0f888bd0276009404b400b800622fc042820b03c1000600187c11186000400688c100be257c032400180060cb400b800d1182230c02f88bf010a22f409d88c5001600cc3c5869f011e01f43bd802f06de00c40008277069608d42288035041e192c2b48757007e01bc30c816f08c900d61968017001a2304461805f00ca22f409d8035023615b427988a70dd600fc02e4035917a04ec08f8579047d))) (q (ReplayFast.packedGroup 4 0x1404289b301e9001600189f3000622f409d8009000a10340b580790016230400a88bb004e11d404b8001057608dc06284bb1185002e19a80030012001420688bd027605ac04b834f117e059c0b286cd013a231413a8411081e031c03c87c10af2010445d808503e2002c375883b005a0fbc075804f00620182005c00b117e00b2005c0030012001420688bd027605ac04b834f117e059c0b286cd013a231413a8411081e1f042bc808503e2013c0e483ef007a0182002c9ed117e000400580050d3e230c3c58017001a22f441a85790006000415d88bf010a07c445e813b005e1e8c4f98b7307de05ac028400b917e005c02380011186001400588c5001a01cc0b289d2802f000c45f80011186001400588c501fe003404289450d9200a400b802b007200fc03140178006230c002800b118a22fc000800d0d920a5407f894500520aec04281f1117a1e2c34f812b01921f042c481e1053a00941078883031e03a2006c003008e07c40b38016800b000c45f88c3010a003400188c3000222fc004804703e222f409d8005020e05ac09a8070800b000c45f8047000207c400f800311862cd445f8047164200044e5873b006a2ba41c8868f16c62b2421887471876300400c8a63024620e4344892f029e02140028055197a03fc45e88c10af2) (q (ReplayFast.packedGroup 2 0x4076850300920b9a000c8bf118a001c00188bf000a230c19688c5001609e43348047000203fc011801b03e207340568010800f00b4001800b11860cb400380df0021001e00188bf000a002c13c8085064a19a445e804911860cb4000800903e204ec46a83b516ca0fbc008840d015a001a005c003117e) (ReplayFast.packedGroup 1 0x8935000500060058005117e0004460861f1186003c0094001800622fc00288bd065a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000002000040080002000000004000800089000000020040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000002000040080002000000004000800089000000020040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000002000040080002000000004000800089000000020040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 53, 84, 87, 91, 107, 122, 157, 175, 186, 205, 231, 234] 0x48000002000040080002000000004000800089000000020040080000000 hsat ?_ (by rfl)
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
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
