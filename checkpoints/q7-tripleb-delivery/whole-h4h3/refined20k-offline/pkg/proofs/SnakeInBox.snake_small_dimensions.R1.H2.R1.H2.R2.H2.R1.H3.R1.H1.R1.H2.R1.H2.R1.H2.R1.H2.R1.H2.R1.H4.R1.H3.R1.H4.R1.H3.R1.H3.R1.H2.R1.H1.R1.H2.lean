import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca31452865)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc157b2f4)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x1822844f89d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12e82c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13225c4a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdd5b3364)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2d44e895)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x110619430)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x122894)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x105603262)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xea5cd252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de3ac738e3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1388c0)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xc8589310)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12222408809)) (.fork (leaf 0x14e29451883) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xffdf825e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe3dc024e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1622bc568ab)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13683c)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x124898)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc2a853)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1be2844f897) (leaf 0x14c868))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf1ddc256)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x125643274)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c4f89b)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x113e2026a)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123896)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x20230440841)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xee5d5254)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4561234)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x12163b272)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xba1540e815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x102dfe260)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe6dc6250)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be35c678c7)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13783e)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f44087d)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf5de4258)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0xbd5732e4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x128e4a276)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x72064)) (.fork (leaf 0x1c22844f899) (leaf 0x1508f0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfb5ef3dc)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644a889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdfdb824c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1be35c4f897)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x111e1c268)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14224446889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c336)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2844e81d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12a8a4)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb255d2b8)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11f637270)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 13 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19a2744680d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xca58d240)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1308b0)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1288a0)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1722dc5a8b3)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11762744c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee1cc33863)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x10ce12266)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf3de0258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba56d236)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x126e46274)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 23 1 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e891) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfedf625e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe25bd24e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3945a8a5)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x114e2226a)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16626c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd5da4246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xa213c2684b)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x109e0c264)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12b8a6)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6565234)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x12363f272)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xce595242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf616c1d81b)) (.fork (leaf 0x16a2b452825) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x103e00260)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10aa13) (leaf 0x129822)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba36c6a8d3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11b62f26e)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3345688d)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x134838)) (leaf 0x3b03e0700d91ac3204c058)))) (.fork (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x85)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf7de825a)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0xbf57723a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13c848)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x6604c)) (.fork (leaf 0x14227c4e821) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfadee25c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644b889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdedb624c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0x1ea3545a895)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11161b268)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd159b244)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04406)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xeb5cf252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xb155b2b4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x11e635270)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x120890)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x15222414809)) (.fork (leaf 0x16629451883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1005f93f0)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1762744d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe45c124e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1de3ac578ab)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x116e2626c)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xd85a9248)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x20238440861)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x133836)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1be2844f88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12c828)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb956b236)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x125e44274)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f88e)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744c821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12f82e)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3946686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12781e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2d4568a5)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x11462126a)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1a625449883) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xea1942a845)) (.fork (leaf 0x1622a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b866))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeedd63aa)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb5563234)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x12263d272)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1035ff260)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc8250)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11a62d26e)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdbdb035e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x17a2b44e88d)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f460881)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12d8aa)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11d80a)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x129e4c276)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfbdf03de)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b924c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c4e89b)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1358ba)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e23a473869)) (.fork (leaf 0x1a224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd2d9e33a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xce19431843) (leaf 0xed5d3254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x139842)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 17 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1025fd260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c678af)) (.fork (leaf 0x17627c4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe65c5250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1da394668c5)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x11862926c)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12581a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c440871)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10d613266)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbc5712e0)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc758730c)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xff5f725e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe2dbe37a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c578a7)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11562326a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16a2644a893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd65a5348)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61ac2d84b)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x10a60d264)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf0dda256)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xda13425845) (leaf 0x11b806)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x13a8c4)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcf597242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xda19416825)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x10f1d3)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d895) (leaf 0x149862))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe95cb252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1d239c728e3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11c63126e)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdcdb2362)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be33c4f88f)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10fe18268)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x87)) (.fork (leaf 0x14227c4e899) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf8dea25a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc05792f0)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x15224444809) (leaf 0x12be50278)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11e80c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5a034)) (.fork (leaf 0x1c22844f89d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12681c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba3544e895)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x10716f) (leaf 0x110e1a268)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224447889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd0d9a244)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x105e04262)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xeadce252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120810)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x15629451883) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xffdf83ee)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62744d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe3dc037e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac568ab)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1368bc)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd7da8248)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee1cc2b853)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10ae0e41a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf25dd256)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb8d6a236)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x125643484)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13a2444688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11f80e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e899) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xfcdf23e2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe0dba372)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x113e2043e)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd45a1246)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xba15426845)) (.fork (leaf 0x15229c52889) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xee5d53a8)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb4d62234)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x121e3c272)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x102dfe3fa)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148860))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe75c738c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c678c7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1378be)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdbdb024a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023fc4087f)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12d82a)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0xbdd742e6)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x12964b276)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15623445883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x14227c4c821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfbdf025c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1722644a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdfdb836e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee35c5b897)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x111e1c436)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16224446889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd259d338)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xecdd2254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x11fe38270)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcad8e240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x101dfc260)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62744d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe5dc4250)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ba354668c5)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x117e2826c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc35863)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12422)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1be27c4d897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf45e1258)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbbd702de)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13b846)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758723e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12620c09803)) (.fork (leaf 0x14227448821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfedf63ea)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe2dbe24e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2dc578a7)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd5da4346)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xda1ac2684b)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x109e0c416)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf05d9256)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb6d66234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13a844)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xced96242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x103e003fe)) (leaf 0x3a43c86b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1298a2)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x11be3026e)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdcdb224a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2bc4f88f)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1348b8)) (leaf 0x1151d9)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbfd782ee)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13c8c8)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 27 1 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x1822844f899) (leaf 0x150870))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfb5ef25c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b736c)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17e2dc4f897)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x10a16f) (leaf 0x11161b434)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd1d9c244)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x106605262)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744681d) (leaf 0x14a864))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12a824)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11ee36270)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce38c53867)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc9d8c240)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19222424809)) (.fork (leaf 0x16629c51883) (leaf 0x154878))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x130830)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62744d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x128820)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63ac5d8ab)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11762726c)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd8daa248)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea1cc32863)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x10c611266)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb9d6c236)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc658523e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e891) (leaf 0x152874))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xfe5f525e)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3945686d)) (.fork (leaf 0x13e2744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12789e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1da394568a5)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x13625c49883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a453889) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x10960b414)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12b826)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5d64234)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x122e3e272)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1035ff3fc)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b627c4d81b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe7dc838e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x1b235c6a8d3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ba3344e88d)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10e615428)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf75e725a)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x11d88a)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x12a64d276)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x1518f2))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfc5f13e0)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722844c889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe05b9370)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ba36c4e89b)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11361f26a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16228448889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x123816)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeddd4254)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x11a804)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x1398c2)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ce31c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1025fd3f8)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b627c4d893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe65c5388)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3946a8c5)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x118e2a26c)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e440879)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10d613424)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf55e3258)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbcd722e2)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x128649276)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c63867)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e821) (leaf 0x153876))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xff5f73ec)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe35bf24e)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee39c5b8a7)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x115623444)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x124818)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1a233c2884f)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec758db)) (.fork (leaf 0x14227c4b88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf15db256)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xb7d68236)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x124e42274)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x122814)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x15a29416825)) (.fork (leaf 0x1161a5) (leaf 0x15787e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1318b2)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2744d88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe9dcc252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x138840)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4b817) (leaf 0x144858))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de33c5788f)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x110619268)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4f01e)) (.fork (leaf 0x14227c4e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf95eb25a)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc0d7a2f2)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x19224444809) (leaf 0x12c651278)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f448345638742242a2b0c6910dc9157e0e181bd07c1149e0e685268abb152c2d9455b87e614b42b985288ab30fcc0a7854d0a5105960b2894d02bd04f613d827707d104de09e8915026e048c2da413d824e04f42da45578cae197c48b45558df626cc37f45538e161c141f5453f920a108c38586e887530b2c1d44539878e0e7211ec7610a7108ee11d823d07c114f61bb874f0a731d941f54527838e0f82292c5bd133a16da173c2d105ce231c28f452391960e92290c3c90739147e34d8843100d14761ce851b846e08d41f04377920e1d2c1bb874e845b08b411583e0840f081c10683e88a2b351c6ab445388a62f62287c45317ad14362298bd489db114c5e9440188022bc2275c40115dd13862008aec899b100457544c988022ba2203c40715c513062038ae0897f101c56f44bb880e2b7225cc40715b5102e2058ac48963102c56144ad88162b02252c40b157d12862058abc8927002c55a4491888e29a2247c44714cd12362238a648917111c5314489881a291a217c42f146d121e2178a3488831104514444b8882289a204ca190896102450544858896281a05ec8f7017901ce47d807280d723dc035404b91f6012a241c6b5106112062a285ba88db1434287891688b31a64421880888af0fc4231873308b511565f586b717d9114e5e68001179d114631c863b0c7a18fc1f587230e4a245a227c06700c51126480859b12ea1662221c8a51075105e51f8a41081f11b4481440b95720fcc55d440795ae154456c4405958e24fc564440395e62bd4072c0e50ae22402200cae507ee2b9a0c7caa9154e24ec541400b80162a54552400b889e063c2238a6b088a29742218a4d085e28f42028403080e102c2078401001635546a989cc8017002c4ed4401880227a2207c40f13e5102e2058a00880f101c508440388062882202c417145d063e2238445081a10bc2208a7f150229bc5348a5914b629445248a371452112420484051412282c50289f9031e27da224ca1908922852227c447088a10345488a931506113453d8a6914b6291c51f8933148111365418a6d126e29ba225c44b13ea0fbc4fb444b880a27e2224c4e911fd111e52f83f514c111162068443149510362228447081a10242028a1b143a28545048a0b140a27e40c689f6888f11045154445885e28e2221c4430882105c5164443885e28ea220ca2300062892217ca3107e228ca20bc403081a287a201c4070806283a203c40b080e27fa205c40f081627c2207c40f082e354c6a889ca882f002c4ec440f8802279a206c40308122832201c407080627f2203c40b080e27ba205c40b081a35446a789c8881b002c4eb440b88022792204c403080a27ea201c407080627b2203c4070812353c6a689c68813002c4ea44078802278a202c40313d610142038d4b1a92270a203c00b13a1101620089de8807100c2028d4d1a962712202c00b13a5100e4f0840191f62772005c8f7139d0026004897300150ffe004897100150ff6004896f00150fee004896d00150fe600489650015001e0048951001500160028927000d0fde0028925000d0fd60028923000d000e0028921000d0006000891f00050fce000891d00050fc6000891b00050fbe000891900050fae47e88f912250fa647d88f712210f9647c88fd121d0f8647b88fb12190f6600588f500110f4e478800a87a323b400543cf91ae002a1e6c8d500150f0e45d800a877322e400543b5916e002a1c8c7dd00150e363ec800a87171f5400543898d96001a1c3c6c9000d0e06363800686f71b1400343778d86001a1b3c6c1000d0d7635f8006864f1af400343258d76001a190c6b9000d0c4e343800286231a14001430f8d06000a185c68100050c262b28006860f158c00343058ac2001a181c55f000d0bfe2ae800685f3156c00342f58ab2001a175c557000d0ba62aa8006859b154c00342c58a4e000a161c52500050b062908002857f124c00342bd8922001a15dc48f000d0abe2468006854b122c00342a18912001a145c487000d0a262428006850b120c00342658902001a12cc4550005080e22980068403114400341db889e001a0ecc44d000d074e22580068377112400341b9888e001a0d5c445000d06a622180068343110400341978816000a0c7c4090005063620380028313001c2028004830f001c201800482cf001c200800482a7001c1ff80048263001c1fe8004825f001c1fd8004825b000c1fc80008257000c1fb8000823f000c1fa8000823b000c1f980008233000c1f88000821f000c1f7800081fb0fac00440fb87d2002207cc3d3001103661e7800881a70f3400440d1871a0022067c38b00110336162800881970b0c00440c985820022060c2bf001102ee15e8008816b0aec00440b183720012057c18f000102a60c68000813706240044081830e002203dc0d3000901e6068800480ef033c002406f819a0012032c0cb00090186058800080bf02bc000405d80f2001202cc0770009015e030800080ab017c000405380ba0002028c0590009013e02b8004807301440024025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1d44483474d8e9a241a039c47f00e50646000819091d31d3c48346ed8dda2412375c6eb1209239e1f980b2849f093c483425184a2241a12ac255120d0b1e1fc82c684a7094c483456787ee159a0f2c1e51209009e1f7802683c7078c482438f87f60e3a084c1091201040e081890080b7000c02d40ff81fe2402082c1051201041e08389008a530fcc294418b800e062a0f6c1ed120907ae0f5890483cf079c48245998b3224022c9c5931201166e2cd89008b2b165448048db8dca2412374c3ff11dd182637489048013002447945ed8c12240a1cfc39f121513d627a88fe88b70fc422d44f989f223fa277c4ef11fd13de27b88fe89e313c447f44f389e623fa1f6c00907d912b6480856f11121662215c3f30bda1524294404191261cec402403f808200fc482842b12011106256844115622a9c554850511fd236653684b714dd110654a84408203040448041d183a2075c1f045c9964e172459442d585aa0f82240c5c10901149629287750b8a0faa46bc76b0ee6245a446c88d142d11062208a9e90ab215468e48d590aa346a20bc4171485213e4278a529197240c23488c88dcf1b9c48248c9920618f430648bb987a083c61f48b996f219045bd48b78bae04ec1f5800507d122d65d984bd1761227e5c28b79129e2dea44bcc3d0e1a30fa3b6c76d122d07a60f489048fe324140f6892b03d119ee2a987f107d514e629c890a8ae70dd406d833c89bb15cc2ba83e4897b19ec47f44b182da0572249c16d02ba123e0a6814b07c112262a785b2889b00c4080441187de1042223c57f0af20f92222c90511021bb2206c9030c222664306440b8a8e18ec31844078e661cc41f2440584f209d448a44018f2e26e43c9400b880a12c42008407085e2b54205848f0912002c2068445088e2ad455b844d092629bc55484bd1481124e5238a5b092629bc5548a5109ba23fa249ca6914ae299c53e8a8d152a2a82244c48914ee124c0c78a88891f124c0c7848f151a2a8c0058ab68963100c57f440596262c442588b01080a2c0a258c42f15a21304275848d88062bf2217c4b1091a1104551842f091e2a3a246cab308822a5454f4441885e2a2c544844d081229ca217c409091229e2204c48d112e227c2178441111a102244fc4171489225e4278a54911b284c21f8a1491172efc0038bc090fb2fe40028bfa90b723fc65487d11955215e42b8cfb112a33e242bc90510ae33e444b8cfa90af240467c836119f5215668c873b1a2d214e69b83ff1a71124669f80091a81123e2448a7d0922213c2228a588913123c42984170911214e52b884f949e11fc528484d986e31246258c3d187e30c44af8c289093241c110819904a920d648287ad08361b9230ec905084a1eb430e482587d620861fa83e8902b06bc0e881908117009404548118a8a16e23f8c6970dd91f7e39d83a68fbb18f431d85528fb71c6448b47d98df21c04219870f07d61c4448b47158e021bec1ae843307d51c3e38787148c1f183c48147d78a6e183a38ac71507d51f5644188728fa7126420c8410892f125c24c83e48f732204439421b84361c34482455d8aba0f92166c90305d60b3430542f99206080c1f582f9060a182a3c7c5b70eea080c1f5477b901226bc405477991fe0a2c15e84f08e931d2448346078c0e240a3bac5b305d216da3b3c21d042e0fa23b2c6750a9216ca3b1cc7f19021b043ba890687a3198c1e885828ebf21bc4d2887487470e8c48544b591fe12d433984ee8ea72404071834f02051d2e3f387e907c9165e2cb89008e7b0b3417c85b48e772324481472991fe13cc142872789fe0faa1a5c34106962452391c29d0f52135a18ec31d063e0fa237fc07d00fe0f8237ac2e505c60f821a6c343069a2452377c9070e9e26bc3a8428591fe13cc14284ee8a2f1d2c48345138a2e146448b4511908a210441f884307d6144428989168dc733844238ce28dbf1e644c9879a8c47035c0b245df8446188a2eec5df0bba245a36dc54b07c91b56424884f122d19263f687eb07c900be11c8231093a1e62016cb2d168500ae2388632805300ac480802d120a00a401788890b621b542b786488dab241448088890b621b5447f46d98ea6241a36bc6b5115a1be232ac2cb0ca91b5648287ad120a127437384d309fa154a367c835136620e2365c4df09d2134a35ec71f0d791b2613282a109e91b1e68383fb1a111b164a5815c8d870b441d346c198fe09f464046bf99c2338c42a885707d51af628187de8d770fac34b87528d73088c1d146a5893a23fa34fc56f10e511fe23f88fe8d1f316c636430f861e0f92345ccb307f232d2340cd230d011a1e16d839c8d0b25841d2468385a20e7a301c6031a591a063018d2a8c3f187c483467d908220fc48b4667893a1e6232bc49d09a519561d983a68ca713d44bd84f6829f053c481864b8c7618da324c9010b2e0be42ca45f38be62402312c49708b5188e1d983a08c4314cc1f545e98bd214a230fc25112aa094a30ec6e51209180e69383fd1a5117be2f788fe8be70b3417485928be31eb42e845ef89de263427845eb89461342160c2c3058218da2edc56f10ed174624e85c78f921e5a2d8c65d1205163615d82ff07d516262d989a10b6916163838709122d160e268898d099d15ee15e83ea8ae324042ca89a10b2515961c483ea8a7b) (ReplayFast.packedGroup 6 0x15b41f249f996b22db24fbc43511561bf24fac6e71356182236bc43d0dad27ce482855307d61a6422249f191fe1f3447f847d087a13ba4f7c98109ad27b622f845a93d72014181880c9287056c4a1816093d3150c4f3c63b0c69279618482f50c69278e482888113c31a744efc8db03b21bb235dc9070a7a08f423486ba93bb108427f84d693b708f41f586970ea1276644087e1134d275e47f84fd08e613d24eac2cd029d274e1a4857293a3241c34e88c70a2d0d8e1b1833c939f1ed421289ca939b13fc2c649cb88d6197426849c98ade1604258890082d705ac0bd8164938f150c0a749c58a9e11f4468862c9387241c234896e854b17b4152860e93671c6c38b8916935f13f423284d4934f24dc4b041a78d46069c48349a5915e0dd437c489b913621e443a49a1920a0d3c01e81e4933b18d4319854308e2154a4c9c5470c6924f623f84ee84ef2404081893d0211068e48381a304ee09524c8c47109fa13ea4c6c41b0821037e06f83e08f1f1be437d83250f1d190e23886430c5d25fe15e82bf0cfd06d60c882cf036a1be220ec41d082125ce1fb813c92e3241c23188c712df241c34e882492db119c27e84d48c97151c325496587d6154c355870092c32034405869912bb14d41f5437b90160dec40249558f3e1eac33e49518fba154c4a5c5350c1525163f187e507c9250634983fe8cf719ec482493f920e11a430682bf11d124ee238863d127318dc4cf86328d131a4434449338fc624ca49bc843108a0faa499c6950d110b5616982d48cab06640c8414983660642030c6551215017e030805f0739051e0a4814707c124be0ce819092570484092813c916f0b8416f83e081ff03fc4a081009117048409283e890ab1abc1ff47af8f5e1ea415589068f5f1ebc482431386260c44418484f9912322c3608c7518be3192412c9070f46145a40acc19185912ee60c8c32890f121c25d47db96fe2e423d9cb5516d11b1e5aa8b6e897312e45a14385870a2c7a35ecb07163d17a61c28b188aef2c1c58c44c98992213c5ab44c9897220545a244b9889e1324597444f870a12e458d440387e2004c116844e870b12842018b08843b1ecc1fc86bc80c70fc403e80670286018a10bc21d0e261c7410b88248267173c09988b6857315dc3f283f30a9614bc2f4408f8572023a03ac2b900e901b615c806c809b0ae40264383870a0e0a0a0c38502811026204888a8897102454d844b0fb62aba250c40909421b1c54e450f8a1e215242bc85710a9249e66f8cea924b33746754923998a334a490ccc519a1247e64d84ec923b31f4647491b98f6323a48ccc7d1919244e63d8c8c9223316c637490f98ba31b2486cc391899242661d8c4c91fb30ec62748fb88aa3092229cb9d08a523e65cf845291ef2ddc5c448f596ea2e2246acb77171522d65a58b608017002c59d488d80162ce2445ca9b09411026445840914e9222e5388a86892334c424844eb9a5e1242260cd311a6912366978d34885f10bc5914485885e2c82005c42f00162c92220c485161510be445848d09d61304220842f15a5222e2428b0e90fb121458644919a661242301cd250c052156689885490b7344446a450f99ee143a42bccf50a1d1436679850c90a733c428644ed994e13b2270cca509c11a2e651868b10b632b2345c68b196d11565f48454899b2f9c26644bf97ca12fa25dcbe10975114e5d78452894b2eb4252448b9756122a243cba7090d213e5a088159656132658b84b988062c12250caad0895100e3ed8403099212e45658aab0941100e2018af68fb72a64363ca711509105e50284168a2b280c20b44918a2a12444298d3c892312446a245158a2a1b1c4298d3a8d8f12446a1450f8a1e341442b8cfe8a1f1b1c686450d8a1a340c42b8cfc8a1b1b1c68544ed89da216c65844ed8d1632ea270c4e110b632ba270c68b1971115627084ed08aa2fda276c87d180913866038c10899b1334270845517e9138643e8c02899b301c60744bf897e133422a8bf2899b21f460044bf980e303225dc4bb097e11545f844bf90fa2ffa25dcc071815114e22984bb116a2ef225dc88b1795129628784a5116a2eea252c88b1791122e286848b116a2ee2245c88b178d121e2768487116a2eda243c88b1789121624284e108822b3c25f448588062bea225c44b099a12ec2528acc8897100c57c44178916213c20b848708961214446453b8a76240a3e8c7d111fd1f6631c863d0c7e18ec3ec86ab07d610cc37d870f0fb51f4e26e83e508721f4a28ec90b078a14723b6c90b079214723b1cc7f19021d8c3b6468980021ac4344481181c612c23a7c90708ce1dac3a746c38b822042309c6170c2620c2167c001102902ce1f982cf016e02ca2efc90b07661b0a1d3c90b04460ecc2ef894d074d23ce2ef890a91e30fbc3e9451387e201c40314511907e2104289851091df0fc4033822500c518961f88624829f05140a74443836606d42214183897a060a11cc90b04721482476caa90a0a2a9a475c4d31306136246ec79513221e6a45ec15d128a05821d0c90b074e25341d046c98d9223fa1d2c3a512150e761ce890a8d9b0e9c485460d8c1a240a305c60b1205184630889028cff001c33f424d849a241a1ffc0010d110fee1fd88bc87fb0ff446e4005800a1b321f3c3ff07cd12561fa84948ea3))) (q (ReplayFast.packedGroup 6 0x2c3e4a98250961b119c1f54b0b8a76200a4abc26d12ae09aa0d3c1a70d422412498c90704aa24c41274a478d66291a584c901069e2c224cbc807132e2032584c03d02012c1e35983fe960b241415489a095ff12f431a4afd820a14ea336c6ed13be0e041f545c38cda170a19fc33f06c52bee48581450a412aae10f8083056a2aaa393c4fd0e4d2be6080806502052bde47f84f3130e13da57ac43d09e506ce11081b30ca91a0e48583b30d052b3e24f84d4958f00d40708100946f10e420e4a038d2601024adc90503c6256c0f5498387ee0faa48ec90713061d3228ac515159e2b1c6258c59188a247248fc515140523ee567891e8d172b3c345487d946e21f2243ca1b090d12fe50d84be899b286c2664485943623ea220ca370909105e51b8440870b105c51b8384885f28dc21745e9882e28dc2f444b9946e105c25c444f946e105c22744a1946e105c250418f946e105c0c744c9946e105c2648b6e916b002c45a48578a2a215a287c5150a1d143628a850c90a714544294923958e248a490cac71241138656784e089db2b3c64e84ec95e72b1c6604af1958e330a577c0e901da0f82576c4990afe1042575c4990afe2632574c0f501ee0f82394c87910fe245a323c8ff02a610c439446458c8e19141f54ae78c7a1032572c3eb126e1aac41b4ae384120b1c48a4ae1920205b40718100947b1ac451e49ab8e9a26ac4744a8f8f4e2a3a0e5c43d115a1be20e2c1c503960f82554c0dd09612a9e5548505154d29764838c610d82297256fc0ef15bb05f40b14adb8cba165256cc417146e113c2e4802c885b1ebc14e8798841308241058914882b10b420a841095af00f41ad810a95ab18bc4d4862c8bcf179c4814ad38c7a11c43184ad1856a087c1334acd910221d2446c6951009002e51b888d15a22c545648acd00152b46242800a9593294c5804ac7997a1fbc65f4a37958e14ec56445159156340220bca37082e109c28a4a37920228dc20b84290a2928de48285150086105a50dca1b146e2412567cca10556327a566c441085d276e4ed8906959712bc23b845a958b038c561c36d06792b063e48a88957f12cc21b841c957b17245814abb8a86173c2dd4ab982e628a42f6404581c22a7a014c0450052009a030c90b078a0182151c2a3055a245255bc2b10521295647f84af08ee13e20d1ca5503460fa255ac47f08fa09aa558c3e5088e2ac2559c7d10f8a09c2558c4b3086e1042535ca6b10712abe3e488fe955b0f94297844712060f943a5842a95570a641484085810a020c3ca4aa5836e0ad41384aa391fe2a8625784b307c928c64838a311209284651a854f1422111a454c8e1115112b648085c50ade12b22adc3e50c9215342ad4a9f8062009a0d5c1ab03b613c254ec4f5035213ba4b0c90507d6258434c83870dd92a6e27f81d909ad2a6627f842113ba26064c084d2952714042818916952323fc27e847109f11a8e48386a3151f11ac28b498393061b62546ca7b1302252a545c8ff07d610cc3944a89915610f4223878e950f23fc27e847109e92a1615a87d10aa6282c4b24a8186de0cf253fc4770c4929f632e84250b05252e481863b129529ee481863b0a6a183a53cc901112614dc2b84a778a02196426c4a7591320ee441d4a738cb2198c2c249ef915610f437c46cb8dce0d9c46d44e989be13a44f786ca94e310a421280270f77038448047b78cca19740af80d712010bfe2f682ff0c1906c60d8819085571edc3dd82ab12091ede3db890693cf00d401342cd92060b344f34a6f91fe11f42f74a6d85d616d2535c35d106129a62848507122d1de6132877894cf05b4071815e942b24142a98a1507d5247662b8c6b18ee2472532c9050aa60fac34c86ec92f325e437648af915e1bea50cc17d1431298e2e083ea8b87170c2db468d8d1a0ffa132c2a104ca13c2530ccd719c9297e1db83e694bb31944cacc751909112e481860b132a1832015c5530fba00aa204c4770c59063e204818f08951116440844494b701a444544458c1225dc2224a59800604f2514c16d1452240a52bcc1d18612956483806904f6187a529cb2702522ca2528cc7f05023202527c90107d2222c01b8276949b151441c83070b75283e6658cd68b33283c2cc4a338912153c5194a4b964e175c5944a4996a22d62523c6b704e129160188276948718dc520c28b04ca23a251fc5430c6e0c142da42af8db20abc28b4a3d8d220ffa0eac1d5039e0f824d8c6fb13621bf251dc16d01ae057a51ccb270b9e2ca251bcbdb0d422f7251ac54f114e1224519c1ab0b75282e3e88555086623fa48ec91d109e247c64b892109c2282a510c639144128c634b86ed07021b624bcc9790dd528be3e886fb145b10f447f47798ef223a24c9c63b132528ae482869d088928a629b8900944f05b448081730fae240a512c191091d288e2958558944318fc48b4a1f98ee32222dec203037216f250ecc89192d286e5ed81a717b92866077815a942f06ec0d084f08d53154c1f586a90e01285634c8608942716540e9859a942311ec31644ad895a283e4ca8596941b229c2444a0b924a330c5018a09999a281e66c8ce6940b1ad445287009407215c429860310b6123434084ea915322a40044a018372080427849ff828a27a44c589c693fb18f41f549fb83aa073c24745698ad2) (q (ReplayFast.packedGroup 6 0x13544ba80430cca04025cec2931739260e13f87711305300621d84a713192ffe2458b83172929762898c3e8d17297434541ff8c1614ec08041fb83fe07ec0f44bfd8a9e20f25e4c8c91791286e2e785b48917286c24544879436121a252ca1b094923e650d88f888a7286c2294b4d893a2d325fdc5350e4d260e4c183e8966b225459a8904915f0db44574bf98c7618f41f54bf7835a06425fac2a9120d2fce452887497e310fc0248aaf0df5296e12a8251033e296a5e9c3ad07622f4a5f7c7c90f1d04ee01b813b12a52fb61d883e6926b0f7449a4beb8cea153c2388ad497d31adc0d781ca967722ac59d4227844e1cd4483405d84e20174133421f852e087c1484be78aaa10d44b24a098f6a1094268490f983a30dc42688fd18b2243c634891318ee2df46448925174a282448f4b77920200f45704aff825a047c21e8bc495bf1fa45c74a49970a227c45c8a489433057c3628afe926b2b7c49a8a18942730f438e8c3e8b37284c5bb859a93e327c433a88fe97cb10ec37c49bd906226f44194ba38f462e8a586cb0d120d11262e2853708912c36586853c97c710dc5c9491d920e1d8448e4ba38f861e625d0c87b113a21da2e0c5310c7617042b34b3586c2220c480451992162d5c481873b07662a3a267c5190842133a50dcba30cca2e82217ca1b085e252458e442f885e2cd24a4cb271652252458a4be198a631441138735120d2f7e29b869d1007200c4de880497bb19d447f4bdb908a241c49b84670a792f6623e8a9c852b0a4414f829512292f5e3f088a7110221da5eac807135a202a5e9c1270246245231fc9170c7e230430649a390ea268c4364bd196061af44808b311666294c58a8576979f020c0b686c58d8a057a5e6c9070f5223a2589c40716252f2e1118b611626241a004c8cf0011232e4658bc985fe0faa5e3c691080e0ffa1a1c34306c52f1622385b2978710f45c94a858c7a18ec5424bc1897a05f431945db9156176a5dfc8a70b8a15bc2df4bbd914e16225ddc54f114e20c24a7c411131a253a48ec69b123923c608e88f097571c9c57b4b9d853624525c9c67509112cde57588fe95e3119c27e84d694df23fc3e68a6e91e31374478494f8086241247bc8bf07f9235647b88d516f22dec5b8894f16c925ce1ee86f50739254655c83b30741248e26982a109a10f3e40283cf10111a8647f8a9511b2063a22cc9a7126e1cec4cc88c71012116435083eb12e60952321c8190cfa24dc40e86429243254448148fb91f6248a276c4ed124512fe27689208917122c25f444188822cd250dc42f166d248e5788922899b2bc46674455899a286c22a8c26972313346114abf899a3082270cc9909c12a360438b92893f127c47f44b7896e23fa332c665120528be0988b9094531d2c5ce492f823a043c5a042d583a20f8416a892e888b111448249ff8bce27fa49fc93f12051ace3da8baa825704ac359456d8ada2afa0b9c16d02e628a42cd46478262191a505c16d02e628a42ca49c9951a240a3dbc6510f6d1eee32886650cba1eec0af49ab856a28ba3b3c2b514151a262be89c888071cc434442dd801a100a08cc12d023106c616f81b08367071c16e81b28a271c4c3b3871d13050b4e1698221033a0b3a119c9ab120d011603f80448287050c04382330a2527d64fa890492671cc44994bb987c61cec1d1406b881e01aa35ec87d0d792ede25e867102c909ce1108272976b19f4288865909a92ece44486ca955b1a7444088da86af2ab4481435186ae0d4448a4bb1819e24525d7c1bb07d52eb648583dd073d2eae2358ba6975310843754ba78d3a231c3aa46df8d3a2412255c7990dbe12ac0af4ba5992e1382076c0ed173f01240134b9d87ca111c2a485e3171d2e5e0d084d6972702241f04b91926e14d44034b8f8a5e14a2575c43715d52bb621b8aec96d329ac1f546b3823a1cb43598b688d5f1abc4f74b8b92160f7c1d146af8d5e2a225c4c8c50dd12e1e25e8942970312f451a479b87c60f7c3cd4b7f82320f9255cc2d705b20f824d4c903135217b2330c9030cc214dc4d48ab88233047c08c85e30ab52df647d892096d7305460e4b6796ce2dac48a4af3889e12e40168a531629298e642868b95e6324c345497589aa25d426b45c58b8a298a5bbc30707d52dd655388fe96df1f243c94a1d98ee28742704b6b987a086c61f4b698e961a541ff4b67987e30f410c88971209257e61e895f187d2d8639a8223120d2d5e485839f12c60e925aac7c9087a1bea5a9c8ff0f9213ba5a6c7c90f4e1e725a2c901021224b4083499b8c66266c31849ed88b61e4a23dc5e508f627b2241c8a5090508ae251845f0bca08aa5a1c0dd01c20f825a0c8a71677111c4364b398a6e220c40249a99352181a058c0b107d12cbe5b288b916da2e0a56dc901084a2b6a596c85314132bc45044b2b99ce214a4c7c7c911fd1e6e3cd898f0f252a3e547890688b71cdc39c83e484571ce423d845a836308ac0cc81bd03612c9607b800d039a00cc58c4b238066079244fcb87113e2d945b645bd8dce1b2c2de83ea9643058c49a815a963f24dc41c4b1b8f8a1e4a329c65311fd24be0d78221125d2c661f086ff004d2c5e21d856d08321042589c7a70f2919165bc864516f5254e480816d020504e648281e912a6079a09ac13502722452588caf11999) (ReplayFast.packedGroup 6 0x22c0aa810b01a204fc040409d8876253a047c8b3189a21ac5e1408d8a360b3a045c09d134102063d3832d1206231c0aa849f08d60cdc601808111fe1e9c24f890308d605140a6814b06620cd44598043006a022c268848f0a3602343318191059e05241c186b706fe31343e489a509ce23843cc84e908721f6420382c10c150206080865d139616442f64057865a0cc448580551206231c0a5813f066a0cdc62a8089151a08ec0c886b711fe127c481846b120a22cc3d38287180607b40f284fd03e6010c3e484e70df21c04274871313aa2a2a02ac905190e0cc41968335066e0ccc02a84b11286057407e8081120619940b7846b05d603643d380cb0086160c47f4055893e04fc482890b190e0cc41968337066622cc3d3805700aa05a40b188ff097a05ec04d817916ae240c39d83b308d6042c29d80b70bda182c32e863b020600f4021803509ae146c393839d06ee234c2a787330e6218b42748bc480af242c07e80fb1642058c2d383a51206199439a873b076611ac26a84d1081a0ddc2c685ec80ab0154198833316ae0c0202ac7a7093e2414198832d066a0ccc06c80550cca05bc0b6890308d6134403880ca80ab0ccc196833101b20a343d3849f027e24144858c87066a0cdc459816311fe12f41868b5712061cec1d983af08d6042c0688111122a0fe410c81e903da1fc401d8043006a31b405a80c9180629dc33180c303060614047808b0026015c02a851d073a09bc46986b70a9e0b3445484e510651a0642d868089cb1b54393421991662cf410c8b54851b24144858331065a0cd419988b3051a0a1c1cf839d11fe07b41d583af01f6033c59e891504322d5209fc13f0bce0cc41998b570601109e5ce81ec85d714ec0ae866505d5032e0f281e901962ec2186c7a70e562bca175c9031352231a09fc90b0666179c1988b5707660cb46438903118e11ac19a83370f4e109c3d3890b0666179c1988b57075e0ecc19680d91206231c2358905066a0cdc459849f027e19940b4816d09aa13440dd807103ca07a414380cb019e24541b9836b01f6169c39a8bcb179a0ddc3cc886b10ce0af41f582eb0a8a1bcc2dc86c318e504fe24f87a712160ccc2f3833116ae0ecc19680d9190e240c463846b120a0cd419b88b302c623fc25e80fd027e03f448583330bce0cc45ab83af065a03644828335066e22cc62a828703da079406780431396041c04d8b3d122a08645aa413f8216026c088830d03d21fc40218c030bc62bb42038b1306ee1e64435813e884f12c40ae8665084e179c19b833302ba19944a1808101fa12c4485833116ae0ebc1d9832d01b2241419a80cf122a032c0f2804309a2129c4d48c090a2e2002213c1e918da129c4d48c090a2e200209fc72709ca1dd2061c8ff093e08e43b683770026239c06187270116173c09f808c82172b5c083810b084e272a186c0cf12160ccc2f3833116ae0ebc4598b3d122a08643e486fb0f3210e460440d992160eac18680d907492cf61b8820895e712743e28798921f2f8461d890e91b32cf446c8af28a2b2f8461d851495b32cf446c8ad8923f30ec48f491197c22442347cbe10d1d0e1646c83848bd323642f444b991b22cf425c418f91b2063a016cb3d0059132659e88d9099122d659e88b480172cf40058b4b16c5180e61d86028d0330ec3404c5797c2315a5a4cb3d16912d1e59e8b4698b32f8462c4c6d9932241463681ec99331ed421484d093a31ed44e84c2383da0aac4828c55184607a264ac6ab192a259264bc1bb09a132564be86fc89cf138c27386f89927108426d4c8f8c9215344184c8d8f9a322e21c86f8990f240c2f0865111c612a42be866f0c99320e210841b07d619245354c7d92160eac1de86cc98f723443f086b5107531ce2e7810498df10dc5e24c6d8556308a633c545108a26d24fec63b13f9318e15581e498bb1e9c1bb43038f9a27ba175c54505d620dc181860698b7238c254864c85d70bac184883698ab241414e89a0900f14ec4034b0b834e1fc2403c807137e2c2a629cb350205314621e82850f1d313e3e487969887240401e8c42989b1f24200495992b2078a621c901016e31061ad81008283220c439413f828204fa1f6c8ff0f922bd215bc2b707d901e621183ea80ef01e403b810892bf257c6144c3b9a3e234c690489f96e6227a4bbc4d512ee136261cc5a718670f144698bba8b1b06ec2c64c2f88360634482894f06b607a2616c9070e561e9c4744b3f920e1a5c6074b3d967a179c59f4c2b92160ecc114839e984f242c11883c90b4d259e48583db04521a0a2d3c90b12ce0e722d2c5a50b4e29aa612cb1119b123ce48582d112160f244794b2380e207923edc2a916451a7e444869e81cf210c40640df81ce037a243c56f10e508963ed848680e3109c021890080c701c411280629847010c2684b17894e2c5a610c6ab0df9095e09e822304ad306e05c810491531f2c454444f91b223fc54a8aa7089d128625088d991b223fa35cc3c90d71306620388dc982f1f243814c11957e30d2607c9070f6a11ac3a44c0d910220324b3c96707451d36483874913721d32250c4a1031e2a9c54b4c0b920e1e8c36c4c0992160f742f38b610d06241c48185e3080d2eb62f38bac980f2a3415a821e980b229c3f08872936b20dc4da8838938b19d44e24c0389ae)))) (q (q (ReplayFast.packedGroup 6 0x4dc24e805515d6242c05a81f901020ccc33a854f120611ac2f387b506620cd445988d3119e23342ef87df0536198c06c87310e661e345e284470c922e8421f8a93008a29c426b413793d22b5423f84770c922eec53586b707d609bc54c8431019205b414f80310b1204dc08140d9828a179c481893b15d6153c23587b518ba29fc28b86490d222f1422383e50862036214dc49d120611ac3da840d0c36115c324829b035a2cfa14dc9a91792273464941ad87120c9c41b4081920611ac0a2814b0bce1ed4198832d066a0cdc459849f02aa020c54689cf11fe064416786b7010206b414987dd081a0a34160853b0c162304539867905350b0614981070202222c21483f509ae154c27389928537264c01542938dfa25f43804219920611ac3e486f90e0210e43ee840d04321ccc20386490a9a20c4146c8cf119a29ca10cc46b14fe2d3432483e511c2153453988cd106107e648580b5028a179c02a88ff06de240c2358331066622cc3e4843d0cea22bc3ee899d07961f7c305873d0aa611c42a78636830b0dbc1b68081151902d64858231016a0cc419980550f6a321c196833711660e7c1ce873b120611ac0fc890b06620ccc481839d016a01543da88b3093e020c47f8a99184e234c59b8bdd0a9e2fac56a84770c9230e453588390d620fac0c289e483f312c44a1815d097a19940fc8337066605743328943097a12c4198839f120611ac1ce873b0f6a0cb419a88b30ae6309c46989a90a9e2b540da88fe83f3309c46989a903e623fc2c18beb0f9210f4210873d12c907ce0ae8665022223fc53e858308522bf20dac54f093a160c4d7847712ee320c26f873c830b178c1f2413f82d205ec0b1411b88722632085c5e514fd02d61988333121608c448583c50739015605a87a700aa1cd455786a50f3103f634a8a8e80ab015424e88fe80ab02d402a808f11fd034638983ea8197153c3d3890308d60cd419b833311660fbc01a8027087e015c2d985b9097a299c3dd840d09aa18f431d86170c2a076c22b83eb0c92169202bc86b0af22c4a02ac333190e015c19b818300aa127447f405586ea0dcc1998331190e242c09f805500ae31f43d38145120624141968335066e22cc07e848f03221adc06580b506ea04fc02a805701a21e9c481846b120a0cb419b8333007a010c26886650f6e044447f810b0f92313429d879910ce0612065c1e9019605bc1d7815f0d9a12f408888ff11a6042c3e489930172046a0c1c16902f6057a08dc2170e0103f64828035004e032c08d816f02c903ee39587c30f31034605a80571216321c02a890506620cb419a8337066622cc1b6836f06d603441e281490742123c1d78035004e032c21f816902be23fc25e849d0f9231344c8886b17dd02d605a849d11fd02d64858231016902ee4828b9d122a07b405d8290816b242c02a80b5091e0cd4198819101f61f2447f40fb97d223fa06cc3eb019f14ac21540b5865a0cd4482803503d2033c0f282ab00ae0cdc013843f11660ccc1988c87027e0154481846b0116315406c8035004e240c235811b0f6e2fc447f840d09aa1c4c05a40d981b205a40af84bd01362a4447f810317de161c4e540d981b203f407d87bb0742134426a873b0376232c35587130df90366149829b06620ccc63e891481a3242c1d583bb0d9902d631d87268117242c04582cf091d022e4828035004e07e40f4405780aa0cdc199815902aa02d43d380570e6a263c2554057893e01540aa80b501a2015c05c853b066a022c485813f120a0cc419688b3036a242c02a8903066a022c0688333066e127c0aa80b50f4e015c29d846b027e0cc41968a8101b2064435b81830e66061443388690c921e5c3e387bd0432197408b809d020506d60da80010322052435b81830a9e1ccc0c284470c922c5c21d809d0ea61bf42dc81e90b9e085a0dac905065a0cd4459848f004a23fc0f48c4d16aa19d421e886b0eea085a0c2c3350662064435b87a7120611ac45981b50f8e1ef410c86630cb20614510863d0c7608ec36a83b907d61bf40d48b96836b0cd419881910d6e1e9c485890308d60ccc4598797036a1c0443588df11c206e42ac8407031a134426b8659072207cc305873b11821b3448b88d314e908ee35b8837133e110a10cc903081a17b426884d50c7218f431d88c50e8a1d040dd83eb03e61b5400241f38c7a18ec510871107d5060e19a83311216015424f80570a7602d43d380d101b2064435b800106660cdc0ac81550116240c235813f116612ac3ca87c70f7a21ac46f88670ab2061431c863d0c7628840c1845707ca07cc617818d0e361bf20f9c4d1082217fc0f983770daa177c469844283e7135c0d483ea830b240c235860b118d060e30d8619106103660aa8159066e0ccc24783ef11fe1f2462684ab10d6219c2ac840681a302d4199849f066a0cc41968573011e23fa061c1d30b6902d619a808b00ae02e402a890b029604fc198832d11660224546823b03221adc167814b151a000447f849f120611ac48287a7050e1f240f681e50df21c0402184e90872085c26b845707ca1504273814e81030cd419881910d6e23fc24f833311662f7421e8a9102922f0c2a788690b6a1bf46198837070e1f7c17c4057893e015c0408373011e23fa040c49f121601544818905065a015c3d38337066a) (q (ReplayFast.packedGroup 6 0x1ed408ac9e313b1034e01a89e7022a041205dc39f073a034c05d40b586620ccc57d408b921608c419a8331065a0ccc2b98337158602d42a780c312160dcc0c180251206231c3f088b3059e1e9c221848f0116220434e8bdf0796039c402843f004614ec47f81050cea24ec1b685b4888711ac258894302ba0e7425e866511a618d40b484d114d606ec4fe40b5866e0ccc1988335065a0094061890b06e6240c463846b179e051436288ff00aa19940b7816909fa13fc4ec80b5077e08c41ce43738306240c328857d0cde316a1b2c7d1075508f611e84670ddd060e48582310fc2240c0c185e71216030c198833311660e742f08943186617942a784bd0d6228a421d8bc483e71a543f388548307242c1188903118e0cb41988335066e0ccc2f380c3073e0e7406985e10177240c235837306ca12c44a1815d030619940b789a901761ed40f9442788d627421e5c9e7004e241421487b50d3a236a061c0c30462242a0c2c5510a76239a021c9b30b0a07b40f480431209030e0128903118e11ac061849f1166242c47f842717ba252c1e5814b030a1f842a7893b15ca1f2432343cb920611ac463842712962f7447f8083093e0cc4199839d0796231c235832d066a22cc3f0854f12760c644698a6b0c6a18b41f5872708ee28d40b4844710c217ec446442786620ccc57d43ff88f21cbc31243cb865a0cc419a833706662a043f08903118e11ac24f88b3073a234c1d283af010623fc39381690cca194432c86630cba058c25e81110756041c4be87cf0f8214ec27c867d0c16186441c43bb94a20fa413fcc7f04fe32021dcc7b50aa628aa1d7c153030e0a6a1d5ca8715150e96098816705350e462308a7e81cf1a6c07343838d2a1ac41ff437f923a2c321aec35d05250db62e785d707d5030e2f383310666030c39d8b5682d305a44bb8904860b061c0b3872709f225f454340c3818611ac48142eb8e4e191c218898909f10a6e49b883b0d9e1aac2a383ea8187242c481829b0186242c2f38331066608c417540c384621f84198833311661e9c2f3839d11fe020c24f8afb17ba153c469883914d62fac42289370e4e10c406184d685d7242c1e2839c8537240c14d87a706660cdc2f3813f004a0cb4198833515021f841b9836511fe020c485849f068608c42f3839f073a034c182858309ae2bc42fa84ff0a3e0fac49b854705d50d0e3f088810d3a277440289a70bea26ba182c905173a2c8a175c8d30d9d0a6e2f089028507234424142178a8e1b3a0fcc9f5084219ea0bcc73d0c0e0c14536416991d601c44bb8c6309a9053e3318659122d036648282ff1846085c00f8512819725d426b84290201032621c8af68087010c39140b7992a0faa05ac90506860dc459e842680ab05a40bc8162804b242c01280550f6a23fc017c7c9005d020605b8ae0804b015445980b50192179c48180d9004a0bac47f40578afe3002012c8ff1216321c0648331059e123c1f78055010202d406c833706660cd41968ac30a9e0094481846b0bce1ed4459849d03f219d4065805711a6233c46687df127612242ef843f05360114538866309d2135c0a78a9310f616f206cc0251216032402a808111fe0dd419683370666240c23585e70f6a22cc3e4849d050631343cc886b11be238443387310e66101c3ec855b0ab2103429d86650f6e044408340259216032402a808101b2009447f42c1991e0f9210cc53b020d009624f87b506620cb419a833711660a0c62687c910d6219c3cc87310e66101c012836f036900960aa89030bce08642ad85590d6e14ec0c88101004a123a0dac43d0ec9036602a8081016a242c064814b02aa127c481846b0bce1ed4198832d066a0cdc19988b30ae62b0c167848f0dfe153c1f7802511fe273c02b8101020607e454c8675127616ec29d8abb11a6233c3ef83eb0bb226a430585df167e198c3b48a208193321c02a80b50f6a242c198832d066e0ccc459839f073a1cec481846b036a0cc4199839f12061cec1ce8055010202d424f88d301920ccc198839d1216015404080b51206234c1e2849f065a0cd4459857301b207e447f40c98582127c19883330bc61794064828311fd0b0647f890308d61ed44598c4d0f920a0c46f88e10f321f64203860b0a9a14ac5698294836b12c44a1815d097a19944d481f3078a234c2a78ad5036a23fa158c4a70836134214ac55317cd0a0e626886b023507e62a7867515d618d456a805708ee28cc3248a6b13f9036619883330bc617940648aeb11fd032660483e50d22146205ac33106662bea040c90b0462242c05a81451206179c02a88b301b20db41998331066e0cd41968c8700aa02d42f3890b028a07e404080d911660d941b9818311fe31f4485828318fa242c46888d307420ebc48a82b1156e032413886b7053e0862141c7c9120611ac3da849d052a240c1418a850562103448a866505810a5614a8a9906fe19945db893b132625921bfc903153210344d7863b12c90db617588fe86d718f431d89da85f31c044fb878718ba0faa175c54f0f9219d421e86f9127615543588553178a0b3623b864a85830ebc1f3429f8fd6100a06cc0d911fd04de251847a81b3242c05a814503f20cd4198832d066615cc2a7837100aa020448185e70f6a0cdc45982cf0cea2bac4e2848f127631f415a8291093a) (ReplayFast.packedGroup 6 0xf7c11883c50f4e12743e48b4d073a0a4c3bb88e111be179c0a587d91392052430687b7075523062c888fe8c2f047c30b474182062bf43a047778e5e2f0a026c6750c82231c5478695009908ce2348777046522be39d83b30a2d0456463811491531a5c38286ea90b724ec4c983ea90ab261c205434391020d0a3dbc4bd0f6d0d0e3da8a9908d60d0c42a83d312ee198c42d486991a621a231fc63f120521a648582310b4d06a60ed81a90b69216e23587b50d3a231c359880d107e14444bb84d70cb2108446b844486871ed454c846b088a231c1a1893a90ab111415e86b290432204195c7e110e50ca66708ce30d7e0cac194882090972204602483192021864400c8c70f9f09dc084853b10091f1e590816500fe123a140c6ab050220ea149c6ab05260e041b3875485f31aac17c47c195062c0c48088ff152a2a9c46c47bd90861aac41d47bb92ba1dea3bac90b028a0f7c2d341758312054c0c38ae48247048c0ba473d899a3362221c2b5037e110a379ca210f821f62292c90308d61bcc3f084890e7a22cc47f810b0cf621cc1c1849707ca10e420884130eea1f8427e85030a0214923bac78915ed1da661e8717187d1d9655c8c2a8d73051435c47418cca26a239ec59111fd036625184a701b112262f1848881a330f461f8a1301a11cbe22381cb8d62072a2c8c7a70b211bce48186f311fd1c8e00084928dfb10cc57b46f38c8224cc22346ef90962a4a01cc03909a11496292829a8d4f24040b6835c8d4b1bfc25845bd810612c22c6cc310c4915262a48afe870f30a444b858c86bb240401e8c4085030e1c1ae40b19732129202ec2810b79014602e805101611a365988b4683e307c40f2467b90e226fc4364149810e2a340e28148826704cc594464188c61852312cc4518ad186e01e895283e307c40f1446d88da24da30cc03f007a236a30bc4a3162518562f28aca83f31ed40fc45ff8a8e211429a85678c76159a28acc3511fa1a3c60a8c71183a243c6188c7f190214543bb85ff1879184e5be8ba509d117fe61a88fd0d1e30544828c71183a243c6188a5114ba14522fdc02d16b517b601687b28bb331fc6408a510b790c1623883048b7b1ddc4c1455d888e15722d8c69d1819169651985128b231274025448b98e22dc45248b99094a2afc5b68b83121230d45ca8c490916316460e89110b1b30c428a4587958e24022adcc7514c515665ca848a8aa310fc5c988fe841b06bc13341e9920a00ec10681e883d707ac4824541835e0642294c7e1159914963f0899f119e1462290c28703c907ae0f6892d03d5146643f87290cfa233441c4513949a2da2274c9251622281c48f44e78fc21ee20fcc55303f1139621086e689bf1fbc3dc417582ea040a244c54d171d115e3f58a3c84331834305866504310d9634e888106c9111646389d8811b02341f0444384620a740418290879723144608916875f1a7444088c710090dce31e8a4286cb14d440743378d222c1a19ac083096e2dbc47f43318cea24ea190c32706421b62196c65f0dd10be63898292851b178c2f283e484772de43208b7a843f23fc3e6847d09e907fe353868c80870e9402141838a9214a20b4c48107d610c429240c384621482047c69d0e910096471866f0c99008e0118901004a197448140259206008c480846b0049022e25e8b20804b240c46385371351008e06187330e62008c25380d88047008c06187310e660094481808f011623fa061c0c30946129c49980d99452240a061c0230f4e012c47f40bb893a23fa05ac99f075d023e19b833311fe0cc41968c4d10ce217c47088df0f92240c463846b066a22cc04787d901ce2a0405a88ff0f921cd42f385e3073a101c4698439074a2eaa05ac94b0c161c9c2978af70872101a045c331065a0cd419988b30ae6153c33a804d98de28a2025c7c90f31010e1d783aa807306ec26a40238046240c25184a7126628a2011c90b0462022c01280c30666242c1b98903118e11ac0c18331065a0cd419b88b3016a272405d8483008602ec061837301160094199890b1206231c235818306620cb419a833701b219942d8815d029605a4011803513ce040457c8103087e14ec05e8039017e01340254023920a1ed44408a2b07961f7401181fe81b30ccc198833502d2030c199890308d6060c46385ed0a5e022c464832d066a22cc1f780d90d3a24844d58445043e101c4b740d981b22d5447f40438fc2153c3d38443091219942d886590cc6057c25e828d09be123c0c886b704762eec4218841119e0d94288867d043e010c3de8be5080e1d3c17c428d8cca241422b8a2b0c7a0a3450c44df8a9e240c463803513ce0404081843f0a7616d4305851f0bae27f2244c7e11206231c4e4846b065a0cdc45985ed119214ec29b845715ca2ddc64b8c02890715e42a48ade82d3242c1e2814901a7123c1ce40bb81860dcc01283331216240c463846b03060cc41968335066e22cc54087e1017605a425e87b70bda1034464853b0a6e184c22b86b701a628920b4c025065a0cdc19987e10186060c48188c7139205a433285b10f6e044447f81070f9214ec28f83aa82d322cc1998335065a0cc401280c31216060c1b983371502240c46380bb0fc211ac2f688c90a7614dc22b8b7701a605a42478191047624dc0dd847b8f4e134222bc8c7120a))) (q (ReplayFast.packedGroup 6 0x2cd43c5809d03f50e1e0028d0f12060134261872b0fc21b8c6638b8d120214445298b030d421af43468b4f16b22cbc2ac8cd516ca0e1c0028903009a109c2038731154623fc3e4843915ee131c2084387804633bc3dc867b182a1e34648838689870014011804d120611ac47f849d0f92231c21387e1080e21cc21c84110ffa26a42618af68033006c00c448b936e303a1c3cc1d120630a45c6890114a62c0c35e868d082e10bc5af8b71149202c45c88b4f16b222e400588d508aa122c61e8c3f0e260e1c3e087b28033006400e8a4e91f331243b2400580460012426c897182907c60f8890a809b01343998731088d184e4fe851588d2182a1c3cc291862213461b88fd0eca31c41c38c150a2a23e462f87610d8231dc489884f0c2516b60418a3a809b008c0268511000a0de43e186b50b5a1be246dc20115ed186e30d89008dbf1b7c46d49b18c4e0a6a3bbc7770aed263e2a78a33116318b44c786348a2314444588bc311fd073e0e785408a2314442bf8579080d1bc637886ec931f0a244c744df89be0e724d5c057080d26965ac8b2e933b1aac41e49958cde15f44c54511804614424c7c83914d627941f5498d945a2d4a260c4710c6d124626084909317194462d42338f4e1de20a4c14904660faa4c4c1a10dd51f3624f866512ed1b5e3e686d6930702441634969887a0a1236cc6b70eb209c2157c2af0cda1b62175c13105d525962a9896508661552270cc8509c1223e447883f1019032606483e481b3008c06c46a9972230d2289c54f146625a44668512811b1bd404644358aa61aa421a89b092fb262c31b4945928a25041f242bf857e0a2c317863711a625ce2f383a292d3153c51985bb123e0faa4aec2030b7115ee25b857a92a30f944a2892d8a5e20123bcc49d009515ee4c78798819b03343bc44eb95f20fa211fc23f048209b2246c5350af505d624684ea816b02d40ba492993920eaa141c8ff0f8a0a0a490cb2f0ab1247e2e585cd122d0c6618c8315073924464b4839e8667063c2bb40d981b20ccc026879113e1243e624875c83e708c448740fb81ae2b7206cc04d0f4e07cc06c80fa921f0f141ce48f98c4a20c450988150c8a08923cec8ff087a19d45374333809a1e9c3e181f301b21e720f8c33303e123c660987e491d70ccc0f8488598f232223f2c4bb112e18923edc691115d1d463d18c0b130a1d420f8c1f1009904ce0998b268f532c9c1b68b288c2f241c1548a5a860b0c1447f4499825a2f1a087c10f0c2d046e24c811a8f3700440078b2488ab23e422a445388a61152242c8f90909180e22984848983180c260448d8c0612323b2cc5912211d8662c8c6a8ebb3164634444188822d22217c42f169112965cd84a48eaf2ccc5a346ad837e301a326c765121507e60fc8904805f1eb4017421988960862320c9511215152e4b9890a846708cc48341498292241a1c1c7e3070514e63ed8904827704ec4804521821e23c2244c167145d120e3998640884f1f94244410b8bc6120a05ec45f021501ae213890680b314ec05e405380b2014c0354511809a001418a890b0a221484481890b11fe232c0a282310a71148618688fe8a2301341ef830d11fd125e390871f14410ffe33785e10c990bae47f815305d50dfe440869d10090c0e2a685e30c610b1655c839e85871f0c5024297851e1482141c8ff08fa234454384f5153a24dc4da883b0a8e1ab439342738946129c1f2420f87662d5a09bc7b5110a04da016c02d0d8d07c63e1879a826f198c5c44005800a01340f889030fd604dc3248447180107c62a7828282871f145508798800b0014481412b8a0e19f2002c00511fd02be0de8540800b242c026830d04620f7c46583c90eea2bec0a283a3009a232c1e4830d07be08c423588c706fe001415a8302800b22cc02687e118ce24040f887e1009a0c3448282450496050c002829707e60b0c0e2851f05221c9c24e87c5151a194c057847f04e50016095800483e3247439387c503e20b141078c2c83e304ac24b86530eba11e45e681f0841f1d643ad89bc800b2414026830d052e240424b81f108f20c0c0df81eb0f4e1f14107879d0ca6238446f87270a221d84356869b00090c0e35a830286ff22cc02687e118ce231c186846b120a24041ff87a9052e2f341bf812b0eba1d5c3ac875b09fe26f4329854b092d0ffe23583ff02561f8422381f10a962e3a0f8c4471166125c1f28437180a253c59a81f10d6a3232465c8d108fa19d42a78ad4904f26542704823904e208c56a4105820e24a408248c9807e27d2460cbd1168d20c66238c56809b20c4481804d0bc219443378c5a906315f402647b78a76182a221c3df08851db6070876c81bb24040b680dd188500962be80248f0322e45c1477981f22452026c04d1215014602882708eef2a5c0c745918f9227ba2a4c6750a9114961388ab50fa217ba1a1c43109f10a4e3bc878105090136292804d05260c541ef823115f50a4e2c888fe82931a5c3b88c0a809b013446083df0a4a0c544818901116623fc22b814901ae0d0c041816d147604443d1829286870f1447f89030a521f8421383a70f220d0a149c8810d3a1f8441841499786111c2318614809b240c47f89051182149418a88b3029208c418a83c511660de4552854f0742091402641499206231c23588ff0216) (q (ReplayFast.packedGroup 6 0x70453e4ad9811a33ba56bcb711709165e48583c504460e8227dc8890b2d131626284fa83cb22040f245c18a8617022c6cc29112e1632030c90b04460182567c90b028a2a2a4a8c4b70e562e8a450c9070d46008a41cc7e1114e20e23a9c7f112a117362a288a10b9a16fa01dc901024a00ec3a94acd9526284a4d0c90500fa1bfc29381991341136e3d3846b09b5089e48581f315860f14483839d0f4e089c3cc4acb914e2ff23cbc9550f2d2b1e49b811687b30f64283842680d301a410346878d0e242a4dec90b073a153c4de4ac392160f141ac4abb92162bec4b1835895471f8449b83eb0d32303232ac1af0ca92a4629d80fe87231ccc1c84a3d908628f2547c0c3121528f642283aa93cb10cc51e49978e760e7a0f2c9e5166a0794482480d900e265c4068b3501fd29c659a834f10e5256653889008e0306e438041e592b20792545c90b078e0d62526ca4d07c92a1634c83ea83cb2cd44f281e4913b227443c8872933320344cc880893771e5c4dd87949503229c63345618f6a158253fc8930a6e2b6a107c20f12150ea61d983a894fb0d1c5614a77868e0dd419e4a75824209da538c4250b29284e60180cb1209282620d8aac93d311ac56741a3920e0ecc0d149cf920e01a44f4403787d2222c01b8952935b26b437344f3850a13cc10083ea9383273c08144e389c6155218ec31d108e30323b7c76f07d51fae55c83e10a3615060cd854087530f141d44687878a1a1a144c635051218b2317c637141218ba392c901084a29e2350c7e1167101e648080790b31175639285d51425022e4e0808b15a9159e2f3814513890cde2988566812b1fac19b4091812a024412640b7885e1a8443e402b9276264c01580b694df01fc01984c894db1374324887294cf15bc453887294bf229443949a5828a240c5a789a487cf05c41f3466f914a1ef22ccc9010ade17142cc415f897a19bc0af4a5d91a6153c56a4a5b8f56293e3cf8a20949b116c4ca4a4993fa240a341c90b091e1a0a521c34f0a4e036a2b9c1d10ae528f638585549477210c4fe46df920a1e8c36f437b8a6e220c1bd4173910605ca519cb43096121b6452886c9223242c48883a2945f15bc4dc4099812e026412649d591a60f142a686ce937b234c1e289bc937f10fc55786f880e301c4482446d877a11b205cc9010172048408240db81b62a0246ccad911b224024bcc901006a2be24a3c90503822c8a296c6650ca20572220c441164e10bc20b8b031602251c594434b83820d2a28cc9bf0a3113260088978897312e42644365918e0d92096c12d0a59273616887ef114e1a7a3e0c7e30f81121e4558486932b1f8c4ea47fd8ffa2412396c0e31399082e0e0820a8633070418c41f383e6242a342c5e1132915ee041857a866f1cb419b435992161a141ce417782ee0d624bec97d0c690b3e11a82ce8933047424c4315862a2302516c56f0fa9032e26a866501951d463a88906944b26bc4ec40ff81fe24023efc8d30fbd23c64788904830b202c0c28838942722841fd49f593ea241a504c5e711a60e72503ca9d07d5134e44184d28327064c5fb45f98bf217d44bb452d92021374444852c940b069c12649f791fe1c9c1f5847309ed27d60cc824c8a5b14b456d49f3920a154c27289f293e30d3c09c49ef914a1f844d148718f92100238fc71f10e127a613d825093cb220c4408901007a24124f0c901069e186a3bac90b04621dd24edc8810ebd26e63f089b893ab1a4c58349d18f5a2a62135c6b70d6a09aa264c4c90ab1273e4958616820f14ec29b8106938319c456a486f920a1a7448288810dc90d6615683588e3f2704437408192020d2404046fb8332273a228c6fb0e3e114224bc9030c1a125c5e449cf8abe1502167c2e3059d1346332816d09a127362c089b9914e21ca311c16d0c4526de1f0855f12f126ce2f1818292f32bbc5cf424f920e2c3c127497196b22dcc524493d88d61e9c26a41418f861ad437c40e581ca050220ec3e5154210723c0c8ff0cea127421e8b528b1f14ec332803f0b1e0402264c4a110fa2c743468b5b09921e044814123824624022cec42511261672475c8ff126e109c21984f28ffb1c2c5d44105820a24023f8c9070e6625c23e0c6b112811ee609e89308e4309b43e886f88e27240409e892b18350d661ac8a5e8e1b0d3c56246fb94421c84228446188c228222cbc4250b2d18865fc8606845f24f447741cf845e073a1a0c68f1225082e1a0820b0fe1174628f83ea8a6717142df451193c22412263c8c7098d134e49b880b01ce18821a5c209069607b2263c89317bd03ce3e4840081d703cc0754205920a081438689791209130e29988451011105620a83e488db0f0448a40ab8156016a213c83f108211b21c3c3c1056d0dbe3d1879886330d3c2b943158d7a172434640eb81d60f820fdc2b5052107c63f7886c822f20ec4cf883681b31f8405a409d884213fc26940059166001448185e11329013654984f4800b242c00283e307be07c44dc85d111fd0016288800506de240c48580d90e6a0f1418a86cd0e760c642f383791202013406b87e1084e19ec43984070f0a237c4708b3510f211ac4e481170876086437d863d0e1e2882002c90b000a0f7c47589b907c6174447f40058fc2240c0268427000a24042888407070e0dd43dc88730cf6) (ReplayFast.packedGroup 6 0x2e0e62987ce9383241c480803d13812dee097813101a106260c3818901a12de6487884d0eb9297652e89049313120c49983e4837306e44c44b7388fe290a389c90704460aa401e835b04aa006438944a58d92182a0cac7eb032a1292521c223027a255a260c63d098113a65d28d0f09d1226616d8a4286bb0c041ae487988d218f454843fb913221e41fd4a858bfe0faa53dc8a518f50a9639d880314f60a945424b718fde0d62317c4710c5d2dbe53484f496db233447b4abd880e2af258ec07104ed00b60168ad6902b20546324a97963a2a5a5b4c13102ce269a5b1c1a71331134e3f084d296c311dc49c4b5f91a62afa00ac223002e0b5c00a44cf90f6133a5aec6250ec128164cc873b14092d6e56f8b55920e0aa4033824c8ebb30743ae45fb8bf600b25a8c3c505961b323aec8d90eb910a64808537085124b64638733080e1d2c4964215842a256a2cec5370b392ce648583c505b61b32599c5270679095648381a50766095243ac72910e92cc622f840c849b241c0d283b304992c5e0a6814b03a12a4648188c7081a112c548860a93e324143d6888113e522464f889048bd322d458a8a9515062a9c2f48890895b108c25647ff834a07ba0a0c6b10df10496452814080b70494023805a877b0ef41d683a084df19545a8897084d309a44b1826e8ff31fe43ff86ec91db1cec4638b168ce3053457444bb983e12ea0adc4bd0ce2056a3d5c73507390cb644988df11861eac196400991c2228c004489191fe2a544768890965f23e44af8764916b2c5445a475d921e1d744afc95f18612b7e2b183e0957b07fc1f2464f8cca193c0ae45618ac20f924acc3c9046209b23bac90b07921dd24a4c0f7005123ce0a288f2912317ec55e86bc8eaf0f74168833c8aef14dc4618891100510a6480889312b101c62148070894312843468757129215da055c88b01560fa256bc90311722ffa548c66515212afe39d83a2952f1a34564818e94df27840328b088e4b19743924a5d8d3a1e8c37644358f8610d24dfc905084a1eb4373418f831e1a343ab8949066522d65478b1d0eae2cc458183328917241c34e88c7091601aa05bc8b5016d0c563d987eb11aa195418a42f78c7a0bda1c2ca8f07091d76625875c8ec3312c3b0476598961d924cacc490ec123f65c888fc91b32e4461b48c1957e23f2220c44116b921f62208b5e80171104005442f885e2d723f5c42f16bd1ece217800a8d8f2364363473791b21eca35ec8d916b5128625086bc8df7128443e418f831e1af21a5c34b120900de06b8036802b005437d4049809226fa372c55f0fd5023e04789068bc31274599432b914a0caa061c0c3121515862b089048a8306f42a043a984460ea22b1c1c314dd03561e48a5c8167035405944f98dca2412153c4bd08fe13e20b7c563121504b6153816e823f047c096420b841624122b5c7371329126e4558b54816f235405b445382da2ce218ac0b108a502de5978452804b240c2b58603171a121405b8b03082e10bc2f08b4f16ba25c4460818f152e0c5424d80248ad702dc5818417085e002c46a8b4f16b902de05b800b169e2d7446a8603171a240c47184a90c9e15ac1ff4a8f831e21f2290c4390a41036e16d80da8cab2d9445c8ad68443088432a485588622efa31fc8550055031e45285288167031c05940df8692037c19e44cf899e18fa32dc7ef151d0f6632d867e86130f6433e408f918e023a17ac2f5061218da3dcc90704461ee2275c901033e0d3c2754595807e00f42ca4701918e2b7a069c0d312151be638086f89247109449149f593d60aba418c90b04620f6c366414796c2242a009c90b04622e2a007c017001e004c48586f5028d2056312883112be205227bcbf513e9068626b81a109ed2d2e47f84af08ee26325a4c3e1006a26da3eac7e10fa90fee41f83fa94ef1f243cc4981838203bc53b44d79302135a4f4c5010cb227a23ebc9030cba1f5a5a3c39b072e093a59ec907167a008a18ac3151606197448144c98dfe0f840e8803109912cfe2a785be862b0c5454a818e955b2ab44824b3d834e145a599c67516652ce607186c4932319d44c84b37891e0f744084b33887a1f244c84b31962a17245874b2f92e202c2372c8810d261b922b1c3a312d6158a0e4c1c90ef12ca639d8b5695eb234c1d1438786fa0e1a28ec5d30b7502763da869d12da02744f583ea85bf005c008890b05be1472484c18902ce0db20b7c16f07aa0d7c5f648fd91fa24244af8c3493172bd447f4559952a063c460855911fe19cc4c54195969e25c200ec907032a0072593c7c90d621be2592c8d314ba22c4532c4770c9108361f0851b041922a64568bc28aef12842bb44e59152241217dca6512090bde482863b0fba1392082c2f705f604124c5c57d0bce262c4814b238f7e288258bc597120d29962a984e589ca2992010c907080e01aa00ec021003a1ee448349ad8d32210c4cc49a5825216fa3fec7fd0e1610844d64559971a26942ac43258b2222ac1928b54961f2c7434644a5934a1292583c907080a24c2580c47711fd06460e3819081870f6c0614539920a073429c4aff8e6a08c446e4afd828a03ea292c52511fd0c1e17483070d9d195e393865695e71fbc57d4adf8fc622320a3c90b07b6051c0614add920a10945d94adb92160f1416583a694fb))))) (q (q (q (ReplayFast.packedGroup 6 0x13ec5f585c482e705ac07281d1055a0b5419f80ed08da2c1c20282a3007e0acc0d3861f0c12027c10940e58cea1a7c2b68a6501a9032607780e48117022c1f183dd13dd022e452890704460ffc47f87c90a661f8429b808b120a27940b984b700fe064448388830fc224144d687c913ca27f429b88a50446179c24780010192179c3e4890513ca22944698675005503261d0873b10162da44ec860b107e210422e80c909ba21da0c8cb57073a155c50188d3097a107401541738a66220c3f0808b120a26b447f87c913ca27f429b83ff02e614cc44187e1011624144d688ff0f9227944fe8537120e088c2f381910bce220c045890511fe1f244f2890707fe229411188d3005612f44c386230be506461d0873b140627645138b5101de2caa0b9cb57117a2ca4501841d144d022e29988830a6e1f8447f87c9120e0ffc4528223011612dc0b9807f096e220c29b87e10f92241c45282230bce123c000819903b2241c0cc82a904460e4c424825b032216120ecc3a10e760dec405883f108a210406489ef066a21dc0c884dd0d6e096437c89fd089505ce561839d1652234c40583a50aae12f400483b7054210cc32f829b0d9226a2045c9070a66220c29b87e10446022c29988830a6e1f8447f87c9114a046448382230bce052c0a681d90a66220c29b87e111fe1f24452811911a60f141c98201078a234c0a6814b0bce220c29b87e111fe1f2445288df11c21f642c280ef0a4e21ac0b9839311a605340a585e7120e0aa411188ff12762b4c5db8665081a165420784f707c2123c58c881d009105ce14d8433028210542aa8477040618cc0b98bb6840327bc38f8b11053610cc0a085551542080457b41d987421cec350837b1016069c42281d904460e8439d88ff0f92229446f88e10fb21f5a0ecc9ef0e3e149c5a8893712ca1c5437c8141082a2c1410181d9103a2a8423b8a490b2618542fe88190c61022e561839d1652234c40585db07fe22f4330816d0cca229406c88830a6e23fc3e4860f01de21ac0ad859b04ca11c42d7808a8c1f22943f08a2c8aaf26540778b208543210441f8a5111d503263e488a50232237c47087d90c16183c2ab870f08ba0a84064470f8e1e1c525a8c63d12762cb65138bb69657220c3f088a50656039426e8bb716c12c462f389070552088c47f863d12762b4c5db8665081a103c27b83e1091e2074024879a8b0b1f844528a2c8a67241c1d388d311fe0c9445288ff0a662fac47f45338cea153c2b784e3887a14ca24ac7c9114a1f644f289650b0a00ac23884e3092908861108bfe95930acc1384ab787aa0ec41d142b783020ada129c907080a0a8c129470b829a052c3854a7d838a2ada503cab51401129654a8a8e85eb129417a8a0694a311c45b74a498a6e179c47f847704b219843058bb7153a29220eac1d51555129631e84a4946f33bc42944158232137420a440b8a8e102c2f3808a940b0b8c264450d99ce14324e9c4b715422edc2a68ad4873f22f41cf807f00fa2ae22dec3df0b790b161d982c48e3f03bc078871e937f19ac33c8916911b1f9c44647dd8a1a257a308c1d113a517ce4808537120a19744df84250fba184430784650fbe0bec2f9863093eb12cc51b441d8bca178c14684dd087210724afc38b12bd265645287e113de03941f18b2091f706ac50b859291ab029424e8505043d1056550841485230a740e282908f4b15b41ab42578766095a074c0e902962c82354c7a50cbe2e2217ec6a9183a19446188b7d0c4a249417e88d48e7b265439e85d891eb23e4597873d912e2daa055c50f14c602aa1f4cba514c623ec39e8925129102ae39e88f4808f0fa402380aa886b22ac21a49eb8ac6241c1168b5a8427084c163495f81d605d2126c907055209321c2c18f15920e124abc91309d3287c5be84e89293143c47acce711ea05d246ac50f174a23540ba4927965603aa48dcce7092223d642980ea91ab2cb407548c999961eca266c4cd19b5215e58889268f672c4466d479398ee246a005c00b11e91dee3d988d48d03002c46a450f9a1e215a1c5cd0f0a1d03ae6878680804f1e4c1c587948023004400680eb114a2fc401342a587660a921a2c55f06890f863bd83e084d7255c13544a7894e253a01bc03712011ff63fe8904877b088c1de459d8cba1672363cb5112150f5e1648a7c855b0f5c15645e98bd223fa35ec1d71291088634686c6837b06f41104563801a158a346c4a10d7913ee27d8900870b0e14346484f833207923ffc9eb12c11eee34789188eef0d6c3ff458d920a304c2c642fb8f5a0bea279c7770bd90f9e297860a87c3281440540b3829602ca12ec905034a14e2127c25d049d0ede45280d909e615521a2c22115bd08be1f78439045e0f82156c345076e0ab41f3458d983a16323b0c1a701191d2e48287f1120e1a7446387a311021d2c49689f48e4328845b64115822a24122efc90b0446177a073c8c701ce24dc3dd4713828e01aa385c5630dc90bf6638870a84230bf417786cc81570844055470b909e176463b465198e2246c4898c770d82317c3ae45d9932a257c3b043bb8aa630841f5427f803224144808a5104fe0eec2ec888b01721c2c13b8b35119112a648080d702da1c4a1ffc8e30ca212a41ff420798521aa45bc405b840e016c1f4426b84d61c821ffc57d07fd) (q (ReplayFast.packedGroup 6 0x2bf41bc81b7032202cc4768907044623fc1ce85e70006241c11181e3036e0044480816d078a035c1bc81910fc223b402483bd073a05642cb83b1003612dc47f8907044606dc1e2813d156a007a001c00300f70cc44ec407798ea232c638401f8cea263200dc9010036007c09080c5063601dc18e832300f6025c04981a70316094a059c3c5120e24040b680d700320ecc05982010dfe06743dc419183c606dc1bc890707fe0f1411180111202035c47f816b0c4612f40be818103220f8c1ee83d503562b6c48341ab8fc223b4294882910562b542388ab50f9227641058a588323241c1e2822303220ec4366419187fe004448081e302da22f4311817d0bce241c10288ff097a24ec47689d90006060406b816b036e0de41e2822303222acc09e8405018a0c8c18d419187fe004448081e302da22f4311817d0bce241c0a5820511fe12f449d88ed13b2000c06b88810332088c1e287e102e606040b581b706f2082c09e8ab5032206ac50b8a0107f6296c373420b8006007c062831b108e0c741918bd50d2610142978ab515422a72102cadb120d0806062831f0635078e0f183e307ba229429441e391fe1f244f281e315b6241a0f1c7e111da22044d388ff07fe0044480816d15fa0f144838223073a179c33a893a820b006408287b883b31bfc249417381ae0d140de856300fa124a0b8c901120e088c06b816d13820d5401e812d02d6188c0c08b07080a069c30b87ce8283241c111890102da035c09689c103c20d5458341398f9212741d540f193a62a72076c9e50c7e2592072c95704be31c2051c8df0d5102863e28bd8813f11f4468840a8023028447f8011013e241422180a30e6208ca064c66b0cfd028e47f8011013e24140508563090604643e940a191fe1f240e588ff0022120c2908b7e813f120c14f84dd13ea2dfa008c3ff002205f40a28935028a2652045c883145d01261be82b68023241c1ff801101161fbc11188a50092032407880e5164206040bd817305c60b9437f88bd02e2027c1ff890701e2022c17182e50dfe22f445287ef0192193c35282db01b20dd419c8b21097a220c29b88ff0f92066408c8223065a028437f890715be0fc447780670272280c0a040a181da1f240cc803f0142028c1f082a115421f043bf84f881db03b437a83f111de04e423f86b114061a4c3e088fb022e05bc1e784c307d620fc150826104c629a43bf84f1087e081204fc90515be23bc03381410e760eb435081a7013d05ce04587ef114a28b20a0c24f02dd039600888a501161fbc441811911fe179c0a5814d02820b6c19c82e30dea1bfc56f83ef01da241433a893b01ca1ac4349853f158d050604588a50fde28b2072c93b007e1f2455083e508ee192c54e8a14811b1d74638865109d10126008808b05b20b5c4f589cd1209004608c808b0fde241c11183ff11fe2294046853711061f2406480f101ca24141548011164212f40a082db05c60b9406c86ff0c9e00cc02485e5039604e20a0c08b0fde220c24341398f922a8411783e4809324ec4fe8937081a103c1f040338f922294098814108662a841db401181ca241404688ff0332220c29b88a501161fbc483814b029a05cc19c82e3065e1bd437f853900661e6c0d38011027201242bb8809079e1c5c38d871d137e190a0b9c88301161fbc24340e587fe023407888a501161fbc06488ff0f92220c29b8907044626b44f289fd01ca0234441808b0fde26b447f87c913ca27f42f387c90cea072c5b087a481e30f8c1ee89ee81cb2c8425e80e505c60b9437f864f01e2072c20e40f1854a2bd401540e5865a06644418537114a2fcc195857501ca10745b08a6c81cb1f24358869312820394404408d914a022c3f7890704460ffc47f82d107660b6416b86ff01e224145aa82a9034a2ae45778255006605ac13a827913460f8c0b988ff114a241c111808b05b20b5c07889050f92066416887ef1346237c3ec824d081e1bfc16585e7011905ce590839f030205c4583835103c6086c24d40f181160b4445287ef0d3d03963c582a0811b112c452840d0fe6199408b86b11655022e44187e107fe022c0a2893514cd022e04583dd0fc2220c533408b920e0ffc04583bd044623fc07287e1110602345ab839d16520ec446983c10d42069c45380c9164205ec078809f0ade21ca04fc9050412241c154820b0696256c12984050566027c16340f18fc2220c29b880b107e0dec0cc8119065a280c55080f1097a11dc2f282f516462f02078c56d07c9023607288830a6e1f8448388ff0116066408c82230bce052c0a6808d120e022c07287e1029a052c1a288d3110624144d685e711fe03c45f588fe81e319d42a7885510b502361a281d50742241439d8a0300820cb45ea8aa1034e20fc42081730192076403f808d0faa137423b8201126e108c0788939089619ac4df825912aa1efc3cc42018c7a117422541d9920a0cb4441819916a224dc211841501e211dc0c841998cf21f2c0044191965a24e2078c0f1120905ce482832d1106228c409881715a624dc211841508ee18c4078c63908a2255437340e5920e022c47f820f074e052c0a6870b120a229c078807f05aa0392078c3ff120e083c0a5808b029a1c2c47f83a7120a229c44483c107660ef411181730e16241446988ff01e2035c3d6865d15ba) (ReplayFast.packedGroup 6 0x2e9442b850f02ea03ac4298ce70f66332c5318c7518ca18940c489c90cea0eaa037c3ff002224040b68afd119623fa02dc083192201fc2548cc7120e0aa411186c1120205b406b8b570d9a165c4e0848f19aa0d3c4248cef01c9011e1ff80110006241425487e1120e0ef43718cc7182a00941548901007a04b406b86c118c212945818a95031e1fac0b688ff171a05ac311817d030219545b380b111821a3c02d83e307ba0f7c6778c9100ee007c5a7827516b224843ae891916fa01bc6148bf304120acc59a81e5058e2be40cf80a7008d01de001805b07ba0f8c48380111202241406b87e1044605b44e08b350ebd01be0c78b5912423074618862518ca221403b8ba514c6215c665850f099a246a02dcc61120a305401283ff171a12940088b0312022a540c787eb0c4605f432a80b111821a3c48383bd025a035c0b5818116ce12a43718cc7055200f411186c102da23fc45e814b029a15640b98207183a30a448c8c310c4a31944428077097e138442b805b003e29f46488a631996133467387dd12be33944298cd719de226466a405b920e24040b680d70b2e270466a834f002d007e4808bd3122a0d54081401d92761f8409282c311a210cc49b885b06ce203200bcc2519de2522001c0030fde005c1f183dd13b5005e00187ef07fe004448080d711fe005c03f807d096e2ae444089ad003a1cec1cb8b69164212f43e483aa803b000c3f783ff002e01f403f86e3116e12dc5c684a500222c0c4808a95031e1fac0b68afd0caa02c418a801f120e088c06b88ff0f9222944658c71003a2c841d184bd11a6010a00ec07d00fe2ae466388b719aa1bd467780831922241c11186c118c224040b680d70ab2056424788fd070e02a400e868f01220264498895704f624ac3ae81091826016c0a0806f0315005e1ff8011120205b400f80030fde035c0b58623117a06040a683970282024c4838223120205dc00b8ab9160e00c417682f101fd024e6638881135a0ffc0088901000605b445e809719de1b8c2ac8b8d094a2c0c54a818f0fd62bf432a80b118c2188c0c080d702d60e5c0a08c130eba0c5447e868f120e052c0a681d5192223fc5db85e712760e6436087c9012631c404f88ff002224040b680d7176e24ec001890704460c5c45b8031173e07f4133847f0c960bea04fccd512ad025e0a6814b1409024e04f856b11a211f407883ea803f000c3f783ff002224040b680d711fe1f2445289e5012e2bf400f807f00fa12dc0cc86f5116e2ae429488df01261cec1cb89d9164211c425e8b53054224ec21c80b9022d024e45283ff002224040b68003012e2bf400f807d00fe22dc55c86e3198e335437a8cef18c230a444b8b8d094a2c0c54a818f062a2434347808319221fac32a80b111fe1f244f2890704461b0404983ff002224040b68003012e2bf43f788ff11a62fac14d409387461564103895718e2234404940b98d620a3204bc3e307ba14a200fcc611852225c1ff8b8d094a00445818901152a063c311817d0fd6195405888ff030212f406b816b0f92279445280030fde05b445e85e70ab20e5c49d820702820a5435f8c1307ee307400f8c6107fe2e3425280111606240454a818f062a243434789070d822464111816d01ae23fc00c82d10596068c6778cd505323244059401f910224dc2ff8999034e1ee409d832f0b460caa00dc61901fd000e00183dd07c61f844ed40178032241c111890106d20d4c09380b9020a09dc0d187b9071e00fc3d781a704361baa001c3ff012e020c483801b096e01f403f8b8d094a00445818901152a063c3f5816d15fa19540588315000633541118c6111fe007c5a78b59124223f434781210d9a034c1ce81bd0bce304c3ae86e3198e324436081af002e1cec11187c90cea24ec4ec80a1153a31c455a895704862b62090c8ff07fe004404b801f0fc222044d6890111a6000c45283a50f9212dc06b812107fe0044480816d15fa234c0018097003e1f8445283a511fe241c00d87c9110231845c684a516062a540c787eb0caa02c418a8b4f16b2248447e868f0dc6331c0418c91096e01f403f8cd50d82052c1a28c130eba2fac14d85530866305c57b86b5037631c43048957034e2b62090cb21097a0eaa062c8a50f921f840cc8471050a13d437b85070a1220ec33e88df0f2d025e63083ff171a12940088b0312022a540c787eb02da2bf432a80b1062a22f42ac88fd0d1e241c0a6801b02960d14609875d11fe179c06b8bb71276188c0c0816b0006335411180c5198e1b8c44087e102420ffc0088901003605b445e88ff15fa035c5db85e711a6241c0a6814b068a025a090c6cd0e7627645b482230d9a0ef40ea8c910d8222942a98433182e1adc35a8c7112ae33bc2648573059e0d341218ac8818b0ffc4838011120205b457e88bd029a006c0a5834511fe179c06b8bb7074e234c04b40b398621894632888500ee0fa204bc993127627c200dc00311fe1f244f2801b11fe1f244f2800311a6025a00dc3ff002224040b68afd120e088c47f839d012e179c4cf801b0cea130204bc3ff002224040b68afd11fe024e45287e117d60a6a00fc07f120e088c480816d01ae00641d9820f091e067404c8a750f71006e4838223074e1b3439d89d880071f8400183e307ba276a001c3ff03c60f14008890102da))) (q (ReplayFast.packedGroup 6 0x1e8c47f84b7189e15ec39887c912a231c46488897171a12940088b0312022a540c7816d15fa0c543f586550162007c60988c11852304447c80d7003209fc5a7891316b224842c6873d114a2794194800700be33bc433801b13ca234c1e28393164212f4015828d08720a1414d400787fe0044001890102da2bf400f8c13171a12945818a95031e1fac32a80b11852304444b8315118223e402d80d704fe2d3c5ac8921183a163445288ff01061e8c25b8c4f11c2237c3e487d913ca0064194873d12a231c4489857b19222d5c00386cd0d8e179c62f88d319aa02cc01580ed19de19ac4c38469069221ac18184070872104420685550b1e1c2438383cb0c1501be463869d110228ac496870708722bdc3f083090b61017e1d98c5f07fe2e34008890102da2bf45818a95031e2d644908c1d000623fc0598cd5078a006a02dc8ff07fe0044480816d01ae2edc25885e70006231c3d1801f14561c14012404792760452012c7c9093a24a200dc9010d3a084444083010035007e00f800307fe004448080d70f4605b447f803d0ac6110c0238735046e258c11a822315fe0094249848f11be238425b852306de1a7444087e112de1efc40188010b621804302867d061204a4064404787fe158c0018011120205b406b803d008e01f401288c70d3a22043f08803100214ec07f81e1015e1f1c37f848f006d011e1ff85630022240401e800302da035c25884930e1602bc0d381e1118e220407f853b100500de08688e6804b0374372401f91fe00bc47f87c9004a0ffc008800311fe088c1de87a30f92001c39d83b30d3a220400f8083096e15ec627892d11be238421c8af713ca1f842aa84450b621c1c095401f8496091448080d70f920aa4096803d02da05ac31184b1176e029446a849d0a0a06041c984f5003e11fc060826c804b000c3d180250e7600dc25b857b0e62279402380111202035c0b6835c808f111434e888108d21d4c0478439057a2bda01bc73b11fe0ffc008890101ae1f240b68afd000612c45db85e7114a279449d8965088a18ec353853b08d6182a012c8ff07fe004448080d70f92000c3d1816d15fa2d5c36685e711a622940cc89e501da00ac23884690c7a12f43358bb7060616b425584b7080e10e457b8555057a1424369870907961d32003c8ff0f92000c3d1822307fe0044480816d15fa035c5ab86cd0bce234c452819913ca03b4015863f08e211a431e8ad3097a19ac5db83030b5a12ac25b8c4f0e8e1d0c20388df1916125440e83fc800700dc3f789070006241400889010446035c0b6800707c60f741ca89c1166a1d7a003c0370006009403f807d0dea001a012c8ff07fe241c11180111202035c001890502da2bf40cc87ef09520aa401e812d02d6188c2588bb70302179c0a5814d072e0e6449d89c1166a0d540b88405160e230c42481a703ba26dc4cc8b19084e10fc55788a509e20494023400787fe01f403f88b719aa020c64889070022240406b8905096e318460a8025171a12945818a95031e1fac0b68afd0caa02c4460868f0fde12a43718cc7055200f409686c111fe33bc0038397075a2c8409f8b4f097a06045ac8b67003e248413a875d183a24644ab80b318e230a435a80a1043e229410482b3158e142c163400799de0ffc03e807f116e020c64889070446004448080d7120a12dc5c684a516062a540c787eb02da2bf432a80b109521b8c663812d0d82318447f89c106aa001c02d807d00fe22dc66a80831922305401288c10d1e15643ae8957119631c202dcb21027e0e8c23682b30302241c1548405160e09440ef8982800f2414483822307fe004448080d702da270459a8cef19aa318460a8025171a12945818a95031e1fac57e86550162230434787ef09521b8c66386c118522fcc46f800707820e8c2ac806f0119001e47f83ff120e088c008890101ae24143e4816d13820d5459a8c61182a00945c684a516062a540c787eb15fa195405888c10d1e06643f784a9198e04b402d8cd50dc6241c11186c118c21564247875d183a02a448c895701662c1c6388769000e19f453d405b964204fc25e8b0705422d8a023c47f04d500de00188ff0fc2011c01b83e307ba020c25b886d189e16ac26583ec806f0ffc00889050fc2241c1de86e3182a00941548901007a04b411180d718c212945818a95031e1fac0b688ff171a2bf432a8b4f01622d6446089210d1e1d7402d807719de26841a78a6f13c22c2401d831907e6052c07481230252017c34384bd0302007c2ff88d30cde00cc1f583f509d6085401b407787fe004448284a90dc6318460a8025171a12945818901152a063c3f5816d15fa195405888c10d1e241c5a78b5912421d7402d86c10106324411180d7096e01fc1de8cc7055200f40968077037a1f1c06984bd030205ec1e28209003e335413a82b312ae0b1c63880ad043d01de1ff8011120a1b8c6308c15004a2e342528b0312022a540c787eb02da2bf432a80b111821a3c4838b4f16b224843ae805b0e761b0448c8c1d0106324425b83bd025a23fc6148077030205ec0ac8b67158633540594077982a0ffc5c68011120205b457e8b03152a063c4838b4f16b2248460e8c29186223fc06b89050f9212a46638c61004a12943f586550162230434786c10eba24645be86e31642179c0378c71143e) (q (ReplayFast.packedGroup 6 0x3c47f40c3875a0efc0b7400f8212241c11480f107b6240c48289670fc2043444080e30f5a030c00783c905c62afc54680bb13a22da4551852d135d04363928900821303c44838905120623fc11483db0d0e229c2a7896711021eb45758675093a274408289af098217d42fb828d0d26200a082c7e113b22d7c58f40ff920a2404212865d085213e426e40f988be17aa078c90501db1f844ed40e987d611942c140e594fe2402068c8b71515032e36089188193017452340c5908a085a060c9050f6a1f9c3f48a0907c902e61828046816723fc3378138815f23fc5538a9515062d641c285e881572e9448c84ed124a02aa056ccd50dc62982054c83f108226fc51e40a18e4e21443778726813f13fc37e409984061baa04bc3dd05a22602049c42f0ef502463da846709fa032a046c6750a9e162421888b080ef128c230406f888e2f8a02fc23d07d5007666584cd003a143c0ba86e3124d016e2a788ad11fe1e0421e8675164e11dc5e240478772241201fc8ff07d627dc239849f170e17ba01bc545143500ce13e826a8057314447f401d8dc6215a00cc08701121932008c54f115a10f433a85888007000c485400788821952001c003002224040038019120a00ac44087a30fde1a740b680d7075e14ec30c801d021100ae1ff80111202001c16c82d70dfe188c08983ff0022240400382d905ae1bfc00182d101ae05b447f8483003224143d187ef005600340a684930b7a0f8c46e8731168100ae480827700622ae200cc01d0031007e17182e503b10076008890111fe000c24181291266006e452843d088e19d459f401980222404001803d000e1fbc46380d702da2e0c08183610d2a278447f8483088e0caa003c00707be0f8c00188ff0f921274200400780321f8447f83ff0022240406b8007120a05b40cc801b0ac6110c00188c7007a1f2400e890101ae1f243f081990ac6110c01e816d0bce052c0a6848f0a36157c0578193034e20345c1884311160fd449b8433003e12dc2008af711be109a00fc0d702da2edc012401d964222f425e84b70802237c150880d034e007439a851b085a0794405853b006e2d1200ec003118e0044480803d07fe05b43f088ff01ae22f425b8b21097a1f240cc88df0542203434d81a700fa22941ce80af11a60f144ea8adf107606141d289890dee21741428af7175e104200dc0030032231c1ff80111202035c003890502da23fc3e4801b010601fc25b84010fc2229400e801f0e6a08d4111851b0f8e0fcc25e89890872322c14986ab01ce0fac59a85ff0252186a00fc8ff07fe0044480816d15fa035c3e4801b096e007445287e1000624cc00f88ff0022240400389050f92006c25b801d0006229400c87e11266120c015844714e100ae2f38003118e0044480803d02da035c30d80ff10f204a429d85ff0ba1007e590839d097a234c1e287bd074a216c1db84390519007621988db0aa9006e0018019118e001c1ff8011120205b457e80d711fe12c45db85e70fc2229449d801b114a1f844828199096205340a585e702da2edc3e488d3078a0a6c21980330aaa1534297871d0e32286437988df10fe2fcc402834f0a4e2c2a00dc01b192208c4366801112020ffc06b84b10bce23fc0b68afd176e24ec0a6814b0c4606040b589050f92000c463803d053a0a440e28a7d08d6252c00e836106be0d5407389150df21d9c07c86b7140d00763e481e7093a0be41d5401b91fe0ffc008890102da006406b8007120a00f400188c715fa2edc25885e7003a24ec45287e10dc606645c684a516062a540c783150fd619540588c15118230a4608855911ea1f24663801b06c20d3c5f980e719de237c5bd86f905fa1f6466a882d105e18d200dc8ff07fe0044480816d0032035c0038905007a000c4638afd176e12c42f3801d127622943f086e303322e342528b03152a063c18a87eb0caa02c460a88c1185230442ac88f5029a052c31187c9198e186c07f8129022214ec2ff8b330a3e034467783eb05fa10cc37c8cd50aaa20b4417881f0e322864405887f0de50066003890507fe0044480816d01ba00643858563117a01f43724019800e006447f8199114a1f240418003096e100446f87d9002224040b680d7120a00f41ad800306ba2d5c2f3846b152100661ff8011000e24040b680d7120a00f413b81130c45001e00188ff003e001c39a823104461e8c00c800700061e8c39a857b07fe0044480816d000e035c11a87c7092600c4089827680331d2c2598a76800f007c003801900061e8c44086df0d3a15ec20d892c8033000c1ff8011120205b457e80d711fe12c45db85e70f46011a003c01f07fe0044480816d003623fc00c8083000612dc06b80070f921e8c2bd8731114a120c01f88a50f46234c1e28393164212f406289e3005500fe3d5843d0cea153c223898b050a16fc09481db04ee00fc2728ab107d61fb4511402b8fc20a6a00dc0110006001c00f8901003223fc241807d00fe2d5c36686c70296123c4698611000222943d1869d11022ab419586f1032e0b0200cc01112020ffc06b84b102da000c3d180190726006a00cc3ff0022240406b816d0962179c47f8afd176e24ec36688d31326154c452843d182e1aac09c4007803e000c47f805b01061e8c3e484b70af6313c46f88e100de0ffc02d80830006) (ReplayFast.packedGroup 6 0x240c02380df11fe1ccc39884471206241402380cb114e003c0a6854f08d61ed42f38aeb0cea12740cc89dd080e192408888b1085621cc55c88cd0a76225443d80e11599041634880ab07d501de007890b1206008408980770bce2b6c0674077920a0f140db87b500ee011c08282230211044e48583c5001e06dc48180210bce08c415a8271020a2b6c0674105920a01dc023827d0d65033e23589050f6a231c34e888100d6023c52e89e3106a101c1c089fd07cd032e46f813680430084007894d121500860108685120502ae2238649019e0f92010c90b0042003c2b388fe80432e34481800f1216051454186fb169e10bc32a80b118c2304c0578921183a1d74483800f1216051447f8675020a24145758c61171a304c54186fb169e024c3018903085e195405888c10d1e22e45b28cef0bce1eb424e89d10042242c48288ff15d6241c030810e8043229c087854f127604443f78399139a2c0c061822511e200746488ac70d6e044c568847f138d007648380e901963184632802109da31c463a86c10d1600746638adb0dc633540554113920a22044f941059216241c48189050f5a041406f8901084a197444485710a621b2c32b88fe81bf003c0a6814b05aa0fbc169894d05a2074407680df1166153c47f8111801e051448185e7120a12744e88675164a0e9a082c90b001e24140a5814d1102041447f810f9206241444087e1135a003c0a285e7093a274433a89fd127624e449b847713321a4c1ab407b9206003c2f38905093a274403d410587de1d8441a40ed86920b2456240e998e21b0450f40e588622952061ca8311fe2a54553873681830004223400f801e242a056c46b08f500b65418b750059027e24e88fe8033027c47f400f801e238c00c409d914a0eea01fc8a7131d00be4ef87fe803300bc48189050032003c43580e4805f003c1f188ff003200fc168820f1206241c5ab873b10be21ac433802f120a23fc24e87ad0cea2bac182840314ee26ac0fc828d01d900be00788e111be21ac481890708d60d2448287ad01c60f8c3c6882511421a443ab811b051e14b4017403f920a240c04e848b11fe1f1424e89d10032003c1f180ad044603041e48af3177223fc54089d9007e25ec4eb40c19206027446588fe815b0b6c3438ac30e250276481890511fe12744e887ad0032038c00783e310be21ac433886311be238406082230d0e03a404e80c315f60f241978bb9156e276423284fd135e284c26b86650cb214ec03881631006202c57c810302fe1b4433e849b07f21efc09a8b730ca502766098a830df624143d688ff093a240c4e88019001e0304111886310d60f8c34380e9160612843f5877b017612145c680b111822a54553868d10be219c4d686450dc633543608105192231c466380e316ca248404e8c1d18c22364597875d1226287c5be8ba5124a309467387dd015a332c34587e5044a2d3c39b41058032003c1f182310d0e240c48288ff093a27443c4810e81d3003c1f18903120a197407489230b3a0ba408240199206241400c8901023e197421288890f5a187407c8057061e121a074c905084a197456e80e881db14ac0c1402f920e11ac1bb802e817322dc561402f920e11ac482828d127e183417f8bc90c72133c0fc4019801e0f8c481890511fe1eb424e802f114a02e407685a711a6006453b8111120a23fc00783e301da240c05c80d7120a00bc00783e30b4e234c452849d12061eb454c80c10fc21ef410780c505360bbc179872708ca284a088caeb087a1e0433a854f08ee0c4c2ae4019920a23fc017800f07c603b42d388d3120602e4452849d11c2237c088800f1206241447f83e301da02e424e80d7003104464548bdd0a9e0fb443286cf14d60282076c90311fe24143d6802f001e0f8c24e8a9901721f2408740b9914a23fc24e87ad153200bc48883c50e76169c26f89d90b0213f44d7866502c612f41f64047920a22043d68aad0d3a106c4964019801e0f8c43488a511fe240c3f080d9018a1c9c023801902b60c140884047920a241c23587b5145602e4023808f12ee0f4c3b98a72813b1f844828881001e0f8c48187b5118e278c22283af013a17d40764111920a22043c189f2821309c447f87d10ccd0306481800f120e238446f89050f5a22045568a5d00d61fc420d878b01820422087c8a717ba153c5438104805b00b42e4823b1606088201fc12f030e00fa086c4750c7a266a076c4fd08ca24ec25e815b0f9a058a05dcb4f12e10246480865d120a10943d680f908d60ac40864077920a1eb4483874b083621ba010cc710d82209a007c905001e1ed4481846b0042240432e807705620432010c021001e240c05d810e8043241401083c9001e1ed4481801307be1dd4118873b073a23fc3f7849d13a21a74076888106fe1ffc071832f0a760242011c0e30692008c3ab410d920a240408f842511121582010c00f12060434010810f920a1a7446387b508d622044f18835021e2c4c060852f0bc6203c51d860a821b127447f4021920a003c48180ed021a1a7446387b508d622043f089e3106a29740858bdd0a9e101c0108ba712ce0e044ec837f13fa0a2c15e85f90c6d043624e88fe81db03b448241098d3a231c3da846b00421d24297838d176a203a078c84506c9003e482800f0f5a02ec2e388fe801f)))) (q (q (ReplayFast.packedGroup 6 0x104c0e984bd022203ec0b180870b022d0c2dc80010db5004e045849d0026241c3d38145079200b42d38147009500b60098057120e231c3f086e3198e1e9c6488901093a2a0c37d8b0309421fac3bd8c71023633540a28aa7114e317c5c68a95089e02bc058845500aa1ccc223882110e6227460a887f1182011c09280ff162a05f44a189e9005a1d740658b7d124a033c0ba80eb01be04346274055920e1e9c0254047920e11ac01c81130245004e480849d0792046c0a288a7120e11ac00782310cb61dd4009873b008e06fc15a87a700ae049c03586a306ee23a402e849d028a229c27f84310072135c332807103a6048414381450cb6003c14b81eb166a0d541af872d00aa058c0bf82a7019a256202ec05d09fa26bc3a78a410ee6196432987cb0f1221d2093c7330f1a2d02092c675060903fe54a8cd5114e241c23580ff0d361d241938ac681ff2a0c37d84a10fd602bc3bd80b108aa241c2228c1511821b8c6638c5f0f520fac25c84890eba1cfc0658c8101fd048e45384ff0862135c0e9854f0cea16d202ec8a707d6039c49b8545166a20dc0f4805d0db1011e32d8047120e015c399878d1675011e009873b0eea196c480890708d6048c07d86650f4e0c9402388e8824710f4483846b0f4e2d3419287c911d2237c470849b15360e3409184fd1482194a091c8a701ce0fac42e8545163e16e41e6891e824305742c081208237127408d41218222250c0be85b68237022c483811b08d62404483830d078e0514453865b05be07cc00982e10e762a3408882eb0e561e9c48e8c2d161a2f6c3ad87590a8a20f208dc49d0116241c480811b02421e9c1e38145087a1f240258c4f044e1ccc0a3873117721fbc1658447113a26e447088df120e1e9c480846b024603ec332893d12da00e454981250d361fec3104125920e1d34244876e8247229c5c94121836e051416f83c7046207cc15a82e104ce2a3423f81111319046e4808145078e241c090843d1202051416f83c7114e241c23581f300260b8439d8a8d0222250c0be83250f920fb4393811b005504863d3804b189e051c5dc81450f4e11ac24d8a9b064a016c07d8bf90cca24f45fd8606823f035c59a8740823705e42c0852c822b101c11941138cca03ea088c4bd0ce6250a087c901110615bc2244077918601da00bc925002d04364708c250ec6287207fcb7d01fd04261118b38820b23fc33a8325004903fe4928a1f019e2e940ba8c2501be03aa07ec8b5151e2a5a07ccce70715037e6738a3681a3307c46c40cf99de143a065c68f0f25031e47c891281671d9448940af8d1a227a054c0a911fd009601288fe81570344485401f92d6007a051c2c51215027609c88fe80ef237c03b401d87ba0072011c0231205024e44380a281230ef4485408985b60f1411181b301a501ee3e185e10cea1aba03bc7b110fe1ba2030c10b0f8a19d424e847d137627b421b84c515d9017e02f8906803b0b6c00e4057920e231c39880fc805b2d3c5418b0309422d640168902808f1e9c481846b135224f401c848c804310644e5401d83821c32007c00f0d0a240a007c01d001e242c010890313fe19d447f4021920a008400e8435003a240c007890b028a179c468810c80471194573401d803a240c480865d120a10943d680f901fd00760108905001e240c2f388ff003a1ed423587c90722011c02b401d804633bc0108c1318522e34481800f1216051454186fb169e10bc32a80b1182202bc4908c1d0b1a176448288970126180c48688f911fe253400e8c91120a229448180c709ce1e3405e87c1088d008e0108903001e241447f80230bce11ac3da87c90722011c02bc057087a17840e580ab0139008e03087e11216241c11188ff120a003c4a689030f5a01dc46188bf00460b443fc87df0e0e1c2406289bf0165008e03b8021120a1eb43fe8903001e242c0a289070446229447f814d129a179c011863f0fbe1bd41f7810e80ef003c482888112061eb417b88ff093a229403080d901c6179c4e480770e4e27c41a484650f6e284a030c903001e242c483894d05b601844768077801e242c0a2807b11fd008e47f85e113e1008601180210122240a011c00f0046051448540238046240c46588fe8047240c010846b120a1ed4011804711fd008e01188fe808f12744ee40238046003c2f38903004201dc4858047019e24145758675072224ec06580890465032e34b810481130ad411889fb0bce229c2a7839115d6192433a88b111a624ec0cc80cb029a253423587b5115e0e8455c80e1011200a40fd80df0a9e19d445888d30722090411f827108fe1adc31b8499022e18e44fe8b4107121b543c4821c81bf1d4402e86d90932045c05585648047003c2f38903004201dc4858047019e2414453814b029a25342a787b503a20b440118611034e037c21081b913be1bac430895c81bf240c007890b004201dc48280470bce033c06f814d02962534168861108d61ed41a481d101c61d5c59e8023034e1d4447f873b120a032c453854f0f6a2bac33a8391093a0664324893b1162234c3ef883115fe1e6442f886b0f7e1bb41c08512819f241406588a708d61ed4463869d11021acc4a587e113c6303452e89610ed6042433e8659092d011e481800f0042179c02380ce8213153c46786771161011e01080771216) (q (ReplayFast.packedGroup 6 0x1f2400c8034804b0074010801307ba00e40078013038223fc3e489030cba0ce43f08077033222943ec8ac301ae009201cc05b1206007447f8013001e0d3c1ee80db0fc2127432e87c9114a02d400c89fd01ae009201ac9030cba229405a802513fa035a012c8ff093a1f2400c865d00ee041c3588117158e02a43d089ae8043007448185370cba241c3d3846b118e181c04f897500720aec269401d803a0f1446987e1114a03143de8042803b004c0078901069e016c48180ef07ba013404b831905c60b9447f8021093a00740a2814d091e2d2401a8155007625e42c38103148604f429d8059025211fc05f85ff00da01d40298073168e0fd417383eb0cea033200ec05b0026240c1ff83dd001e013404b8901003a0c643f7802105ca0b8c356834f009223fc111812d01de04fc02b8cd50dc6331c6488b8d15061bec5a7842f1606128405b89710162294c22785fb15ae23f463886c118c20d045be8925157e066424e88b9114a00940568c150eba03a45d28c2501f205d4075850d19ca283c5318c75010e0894061810d16c9015e24e800f002607043d3846b07460eb41248247041207b40f7888113ba01c457880e68043004c481805b01de23fc45389070906231c23580570026003c480834f0a9e042c2238675156228a4038818d00421d02026c013009a0ce408d801307ba003c02681c7039a123c1ac404d9206016c4808013001e0d3c1ee80db0fc2229405a804d0bce010c4e48547117e230c05e404d80260f7408d8223157e004c480800f069e016c1ee80db0fc204143c08627015d010e47f86750139009647f87c9016a240c332866302c612f451e809d004a010c29a85ff0c4e233440583b50099046e00983dd001e241c08d81cd038e123c08f83390f55046e02d811a823f241c3d38013001e072447f411b8026003c480834f07ba22943f080db016a240c48388c7013e23fc3c086750bc21f2432389b10049044e2b788a706f605a2067c4bd007d016e48180cf00b501be241806f14510436456854f11fe1e0433a87c90c5618a40128a3d1339041e2908b7e81ff21f434040fd81fa21f2009c0131205031e2fd8ad680df229c03740b398e21b0405988bb018d004e3428012802f331c3dd801681f72e9404940a1998e1b0463880c7014102ce61480b3018e213452b40a196fa2d7405040df914a153c33a856f064a178427140d58cea088c1f8847701aa1902050c0e90141035e2f28b3080271e744858012806714dc32e849d0262054c20f84ff0cae13643d087af081e0f8441f88410cfa26fc51085dd07b1006e47f849d0cea1f2432340138066033c47f849d0f92006445287e10332004c2a787810bc210f457b85010a06037c49b8477087a1f2445287e1044606640db83c5156a09f406b88df0036233441689170e061c441e18a8480372b2c35586b113fa0fac00d88f7123d037e57285190bfe168c43940d78fc22fcc44d887f0e421ca2067c8ff093a1f2400c88a50fc20664454854f0f02178421e86750afe11dc49b8af70b6a011c2818acb0e0623341e1814f00ee2a4a057c8a511fe0a0424e87c90032153c2f0843d0cea02bc1f583070b7d00ce0098033133e233406788df0179033e45280af0cf500ce06788df11fe1f240cc88a50fb21f8424e80190446153c3c085e1087a02f458f847f126e23dc1e28032819f2294057867a8127215c4648092817b23fc24e87c9003222940cc83250bc210f433a80af07d616fc57b8503123d02be47f87c90f0211dc39740a1974a028200bcb7d002d02b63d689d11449028666386e310ae3094049c0cf01be03ac0ba88e50921021e25d881480d70b5c11a854080bf1f840734017943e2e9400b4013802623fa02ac14b029a1b92023c6b10dee1572009c013121500864d285b28027229c483854f002615bc32e8119093a1e9c2418199012624f405680210c92101c1f2887303fe162c39380a1066d004e483801307c60f7c24e87a7189d004e02a80130cea241c02380af010e1cc4223805f086e1924035840680bf111c480800f06b6066424e86750a9e229c23585cd0b6616fc09480d70b9602f4281805f079621cc3a084a70c9102be2f282cc808f241c02a87350e62011c21e80ae808f120c39884470f4e12744538a290cf610dc3c28991008d02be480800f06b6120c223849d0cea153c453846b0b6616fc09480d7017a140c2808727064a017c439864907de02ba02fc199120211ac1da83cb0e8201c425383d1051a288410c4047918e1f8448086750a9e229c23580470b6616fc1f580e70252035c28f8b350e82017c08340cd89fe0d0a065c9c701aa169a05ec7a7127a135c3328b1c815f2404007835b0fde19242a084a7091e265c3a0408782ce04c448088a7120e11ac3f088c700ae17fc07384471452242459a8437094e2f8c06b874080ab241c24e805480d714ac4d9405f80e2134202ec67512762fac2f3886880ab10f405e89010cea153c453846b0fc2231c0858383088e006c1f28bc514be253c094811e8027241c00983e307be12743d38c4e808f13fc21884d703a616fa009c013011500b6361897b0901004e24e80131202046c483872b028a1e9c3e289070fc2231c540891d00be00b439384790341005e66386e3002d00b6483830d114e11ac393853d09aa135c21882eb0cca) (ReplayFast.packedGroup 6 0xf141eb80f701a5006600c88ab03690236399873105a20d1c1ee890101ba05b401e80e3102222ac0af814d0a4e2ccc002819b091e2c641f7843f0ab902163d18795010a242c168800b068e0f7400188ad011a1e8c3ca8457023209ca046c90101ba05b401e80e31022057c0a685271666115c002819b166e2c641f7843f09461572040c8cb11fd012e1ee80ed162e2042017cbd70af215fc344845b096e2c6c47f401791fe005c45487c90bca1cba00bc8ab11fe19d449d843d164e2d2c560400b91fe241400585f0800f000c58a800680170234005802f11c6023448080770016238446f8905002e025c054401780ee0234480800b11c6018c48583c90446028c6098b8d00062c5454a88b501fe180c07e80bb016223045a781450b4e2dc43608c7116060ccc47f89051102324442589ad0e5a1a2459084b700fe12f40558cd5002e2414425857f0af21e8c203804a802f318400b875d018e01243d4402f8126242c1e48905120e1e8c48088810d3a186446388e300ee219c229808f00fa01fc01780a30102146a049c905120e1a743d188c71102212c04985790afe0272054c90b11fe1f140a28881114e1f842b5884b0e5a111c2bc868916420fc439c8479095e01fc25e81430ca613bc055879f0b520c244da409780ee025a051c90b028a114c03f854a812f242c47f87c50dae051407180630792088c55d854b05c60b941f781d70d4a011415c843f149a11e425a408f920e1e8c46389c308d21e143c5808f05160af4329404991fe1f244b4400b8016232c47f400b920a012404b808d120a2204480800b0b02038c4dc400b9216088c0248905110201dc00188a70fc217fc422800b15b60f145b489990e762ee434981090bce26e4223859f0b422c0451f400b920a1f84024884506ca318400185ff0b9e229c6098b1511722d9400588e3171a180c0468b03082e28e4587887d04de02c446085430a6a059c0988c7111c2237c440890102da01dc58f88cd123e2d3c3cf89f917fe1d74051816702621f844538b1f19aa21141b28c610d82220464881a70d2602a4469890b04460fdc2ef8b690e761f7c3dc832f027502a64dc8017088e0fc405740a39012186413b4097920e024e3f080f08093042c48288810092241c46387a30d3a0abc41a840680b7000c03788fe80932414440808d120201242c080e31371012602d8c611216238c001810b11c2237c4828881011a24040b680770092028c56d8cc7169e212c3f0854f135a024c48286930d320124001884b114e153c2bf8447051a02d2049c57f1332206c40f809300fa01fc47f80b9091e179c0008097088d024e2a78077120a057c0ae85e7012618d44a289fd0efa277a049c6e319221b046388c13162a22e45b2800b171a180c2208655016223041a08b7d12162c0c0af815d0ab21d740748ba50126298c63a8087044a02a423784770f5213ca054c54f120a18dc31689fd10361754510879f05ed028e024805b18c21b046388c1300062c5445c8b650016238c5c6860311c2237c482808d00ee324466a884b0146000c0248905109615fc2a788a70d321a4c223828d0169028e05b890b044602a403e807f11fe028c24780d5018102de54a88b501fa09bc05888c1002e1d745ff8b4f13f102a64858223120205b40af815d0bce0534054854f0fc2229c4828881107222c431a883f149e277a05ac8ff0cea24ec1f581a901c902be4858223120205b43fa88390153234c1d3864104220bcc226404990ce21ac48582230006238c47088df120a023448080770152012401988fe8093242c1118905110205b40018049133226b405783eb015a014c03f801e815f24144408a3513be19a44aa40ad8a9e0fac4fe805711fd02a6435890b0006238446f88e300ee069c34c80a90006153c0b682cf0f8e12f451a83eb13fa014c03e807f11fe1bd402b40a9806623fa02dc90511020234054886b00b502a60548581137102a647088df120a220452e845112021e8c34e86190a2205b4054869d0f46231c085888110961f842a7888f1006269c2bf8b8308d2101c3aa828b11ae19a42e986370bea25fa054c90102da01dc2a780a905de0bcc08040a995b61f8445388c7074e083c46985e710722c7c3fb8514813f153c33e86690a39023604688fe813b101c15740978cea1022003cb8d01622d3c00340718cea14dc49d8071051a1f8c501408d8006004203bc3e3121500e63d1846b093a109432e837700710136234890b0f4619d45f18beb1276234c2f3828d0f560132038cbeb1276234c4b9406d89062f8c324405b800622a447f40578cea18ba029c0e302da20440af85e7127623fa026c7db16ad012648582d107662b6c2ef822305a62eb446980cf0f8d010e56d890b05a2000c1d985df0446234c5d6808d11fd00ee256890080731c9c26d4035928628cc0a882dc8067153c455867511521f243ec872f08ee179431b402597d61692011cc710d82156a010c8f31215007625b887111fd006655080f2802721142e0400f8f3a242c009805b0032003c04b801d01be23fa00cc01312060f7400e80210cba00942f38023003200cc39d8109114a036408740338fc2240c1bd810e804b004c48183dd003a220c47f8021044619743f08077033200cc34380348033016c00e88ff004a003c00983dd029a052c3f08899093a))) (q (q (ReplayFast.packedGroup 6 0x1a24005890b0752229c3f088690a9e009447f400d8002020c0028aa9001a002e000890b000e110c00589fb15561d2c483811d00b5002e003890b0002110c482800501061a24408884a800f1a140038003002d001e4858003115600140b680010106051422988ff0d12044400e87c90f2200aa002c9010006004447f40018d0a23fc001800100c201dc115807b093a19d400f89010026242c00588a70fc2232c2b38283159e06c417086ff0069000600188ff0cea002c009802d000201f403f8005004201dc0174005800623fc24e88a90afe0012000c00311fe00b44858013093a002c00f8901007a05b41548015036200040708027091e019c16e80a508fe14143e48652800323fc33a800100ee00ba000c013002a2b6c66380031216088c1e2801b000223fc01681b7001606c43f086e311762c5400f8b03152a0ccc45a8675082e240401e816d11720aa45c68c9109621b142498007169e179c2ac8b65062a070c4f3802911fa24ec21f852504f604f40998af90bda2cd4112805f08b203446308c150166243c0438b7d01d2008c07d402f893a0fb42658c4e802b000c47f80150b0222a200ac0010fc2000c47f849d002a01dc4978004802b007c480816d1216059400087e10006153c453800b11fe00b445d8b1516062a5419988b5002619d420b88b9171a12c436285e7029615640ca8b4f16ca0c5449d801511fa00bc11285ed1472292c572402f99aa127464880d1014212ec60a8aeb000900b624e86750b221f245a585e107da2a2426583110ef1009e3f082a91686213c3964005800a1f842a788a70cea10f45a583ed0092011c2da81db158d008648581b1091e02e2002c6751696001200fc0010115005600a86ff06b600f40b681a50552053402a81570abe00a44bc877700d2095a006c90b079205142d382350dfe003200ec90b028a1a240ae8aa903e21db200cc5810e46111a009c8ff120e000c45388a90a9215fc08a400d921605141e48a33046e169a002c8a90f921cba000c0051216000417182e50dfe00341ee800b0026070419d832f003a0cbc19d8003114e153c15482e305ca1bfc16883dd0ade220c00c86f5091e08b416e815d164211fc50584bd02a22b544a388d3034e2afc350401d920227845bb803d003e1a94229889100ca1e6c2f3839b073207dc0fa88ff138a0142009c90b00020b8c17286ff07ba000c0098003002223fa009c90108a6005a002c90b0002241c46382e305ca1bfc1ee800b0006153c002890712160004168801c800b24040b6803d069e038c00f86a51612057c4a9879b0bce14ec453843f05ce16d42eb861306d90006005800d0002242c1118013037a0014001802107ba2bec3f0802701ee19c406988ff1652234c33a8beb0225009e001800b001a004c000802112160f741118afb037a00143f088a70ade153c00c8089091e034c59089bd1652234c25e86a1007e2ef4185843b0519001648583dd068e097434140018026242c483802d1202038c00581c107ba0d3c19e88b3007a2b8429d8953000600bc46380270006002c1ee890101c607041a7833d005e231c01e8ae10a7622cc0a28005034e200c4308019091e000403788fe804f204425b88ff033201bc398888d0d2a217c430887f100e009c04f402f9166240403580dd0dfe2cdc47f83ef003215e443587a7183100b6001856f115223fa00ec53711061c04001806f11fd00662a8879a8027242c1ee8003002624040718019028a114c11c8b21096e23fc25e87c9087a0124455833510d61e3a00cc003002d004e001801111fd003600580190026007400689011216241c1ee8081028a025c017400d92020d3c01e8ae101c605b453789070552242c1ee822300420b4417182e5003e016437f86a5001a1af405f8453072e0e6403a89cf00e6290a010c1c112020d3c071803d12a6242c096816d05520f7419e8363037a02441b887c701360824202891503de0acc57180a7009e13aa00ec0131202038c00c890712160f7400e814508a601fc00f8aba803b000c00b40138032241c009800b003a242c0a2853707ba2aec1e4822300c61ae43f782e305ca028c57480410dfe193c3708a78803b23cc48540138032241c00e80130032241c48583dd114e1f8402140139126242c1ee800b00261f844d6802d04460b8c17286ff004201e447f856d00e100b644987e1135a004c2a7856f07ba06f4111802d007601e44fe805711fd00b61ee800302da038c0568b810f8d0086001854f07ba05b40718053114e057c1f588ff0862162200ec003002d006600c801d0032131a00ec00b12020d3c01e8ae10a761f841d7401992160f74005801d028a00cc026890b07ba0b4400e814504720064001802111fe21ac431802d0792148c01c404d92020374071806b0d4900ce48583dd05a200740a2823900321e8c00580030af6114c48088ff087a237c47083250936218c435885f00421b4c36e87090b861d4446b8598803b007400c88ff000619d4241800b12160b441ee854f00d600cc453886b10ce28345f185bb009a169421f88d30f36034c28d83f301ba2af42e2403392160f741eb80f501ee146c047401d8032000c47f88df11c200ca00cc90b05a21e8c1ee8019028a08e446e88fe8033002c48580850e661cc4001801d011a15a400c88fe811f242c03582d107ba) (ReplayFast.packedGroup 4 0xc39884471151005e00a890b001a05142a780010106001c11889fb03f60aac55589070bce110c48282b5000a0dcc00b85810afe15e400c890706ee28c423188591579006600d87510a2e007400180170b0215bc00a890b001a153c45380010106001c11889fb03f60aac55589070016110c002816d0a2e06e423185b50032175c522401d88c60fac22380190c92264c24c802911a6032200dc001000e242c00689fb1556241c22189050d22111c24188fe802f242c00681450006153c00a80010106001c11889fb03f60aac55585e706e60ad422189050022004c453814d0296002c0028a0d146a10fc022848f157206bc0e781a70ea2005c1f5814906420e2413888d31065005e065899308fe234c1064011828a153c48385e70e56234404a897d002228444c2836a802b19d447f4013921600340a28001000e27ec55589070106000c2a7823103f60aac2f3800b0886241415a8005009606dc1e286c70e76004c33a88fe80270044552826708fe208c3258ad5105a12640938149146a111c24188fe8023241c0a285e70e56234404a89ff14221aea006c90b0016000400889070006020c344800502da058425e801310d2153c453801500020034005805d11fd00562d2806d11fd004e16581f2802300340008083000a05b40b084bd0006)) (q (ReplayFast.packedGroup 3 0x440a288a7029a052c2f3800b000a05b4065899308fe234c3ef820d139a00c40708a9f04ee10fc01b400980321e1c39987310e8a00242238bc5087e011455c87df051218d42d284510c9206343754019802e1cec00a8013121600340a28001000e27ec55580830006153c453823103f60aac22189050032006c3a882bf0cda21640d683eb037216d40e980988033005c00180010106242c00382b50886241400689fb155608c40fd82ab002a00440a2854f120e05342f3800b000a283451a843f008a123c55c81af039e1f7c0d38ad505121d4423f83eb0ee209a200bc01711fe001c485800d000227ec55589070e66) (ReplayFast.packedGroup 2 0x481800f0002000c1ef890a8007000c2be88e317ae0004003890b08862412001c90b000e001400080830006110c1188905001600342f38145029a27ec55581fb120e0aac453854f0026005400b88c50012005c00180010106242c00382b50886241400689fb155608c40fd82ab002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408a008008400008080002000000000000000008000000810000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408a008008400008080002000000000000000008000000810000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408a008008400008080002000000000000000008000000810000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 59, 87, 157, 175, 183, 202, 207, 219, 229, 231, 235, 242] 0x408a008008400008080002000000000000000008000000810000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j7.mp hpred)
